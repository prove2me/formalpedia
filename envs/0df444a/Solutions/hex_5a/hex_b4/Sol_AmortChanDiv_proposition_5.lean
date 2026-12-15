-- Prove2me | solution 1 for AmortChanDiv.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:15:32.615121+00:00
-- url     : https://prove2.me/submissions/d8c2201d-e241-4da5-ab59-6255d0b9eb22

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

open Matrix MatrixMap RegChannelRenyi AmortChanDiv
open scoped ComplexOrder Kronecker

namespace AmortChanDivP5

lemma idTensor_isCPTP (A : Type) {B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (E : MatrixMap B C ℂ) (hE : IsCPTP E) :
    IsCPTP (idTensor A E) :=
  ⟨MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hE.1,
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hE.2⟩

lemma density_map {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (E : MatrixMap B C ℂ) (hE : IsCPTP E) (σ : Matrix B B ℂ) (hσ : IsDensity σ) :
    IsDensity (E σ) :=
  ⟨hE.1.IsPositive hσ.1, (hE.2 σ).trans hσ.2⟩

/-- The trace channel `X ↦ tr X` onto a one-dimensional system. -/
noncomputable def trCh (c : Type) [Fintype c] [DecidableEq c] : MatrixMap c (Fin 1) ℂ :=
  ∑ x : c, MatrixMap.conj (Matrix.of fun (_ : Fin 1) (j : c) => if j = x then (1 : ℂ) else 0)

lemma trCh_apply {c : Type} [Fintype c] [DecidableEq c] (X : Matrix c c ℂ) :
    trCh c X = Matrix.of fun _ _ => X.trace := by
  ext i j
  simp [trCh, Matrix.sum_apply, Matrix.mul_apply, Matrix.trace, Matrix.conjTranspose_apply]

lemma trCh_isCPTP (c : Type) [Fintype c] [DecidableEq c] : IsCPTP (trCh c) := by
  refine ⟨?_, fun X => ?_⟩
  · exact MatrixMap.IsCompletelyPositive.finset_sum fun x =>
      MatrixMap.conj_isCompletelyPositive _
  · rw [trCh_apply]
    simp [Matrix.trace]

lemma one_le_D {c : Type} [Fintype c] [DecidableEq c] (D : DivFamily) (hD : IsGenDiv D)
    (ρ σ : Matrix c c ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    D (Fin 1) (Matrix.of fun _ _ => (1 : ℂ)) (Matrix.of fun _ _ => (1 : ℂ)) ≤ D c ρ σ := by
  have h := hD.1 c (Fin 1) (trCh c) (trCh_isCPTP c) ρ σ hρ hσ
  rwa [trCh_apply, trCh_apply, hρ.2, hσ.2] at h

lemma one_density : IsDensity (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ℂ)) := by
  have h : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ℂ)) = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [h]
  exact ⟨Matrix.PosSemidef.one, by simp⟩

lemma exists_density (c : Type) [Fintype c] [DecidableEq c] [Nonempty c] :
    ∃ ρ : Matrix c c ℂ, IsDensity ρ := by
  obtain ⟨x⟩ := ‹Nonempty c›
  refine ⟨Matrix.diagonal (Pi.single x 1), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal fun i => ?_
    by_cases h : i = x
    · subst h; simp
    · simp [h]
  · simp [Matrix.trace_diagonal]

lemma le_sub_of_nonpos (x y : EReal) (hy : y ≤ 0) (hy' : y ≠ ⊥) : x ≤ x - y := by
  induction y using EReal.rec with
  | bot => exact absurd rfl hy'
  | top => exact absurd hy (by simp)
  | coe t =>
    have ht : t ≤ 0 := by exact_mod_cast hy
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact le_add_of_nonneg_right (by exact_mod_cast neg_nonneg.mpr ht)

lemma sub_nonpos_of_le' (x y : EReal) (h : x ≤ y) (hy : y ≠ ⊥) : x - y ≤ 0 := by
  induction y using EReal.rec with
  | bot => exact absurd rfl hy
  | top => simp
  | coe t => exact EReal.sub_nonpos.mpr h

lemma polarization {c : Type} [Fintype c] (u v : c → ℂ) :
    (4 : ℂ) • vecMulVec u (star v) =
      ∑ k : Fin 4, (Complex.I ^ (k : ℕ)) •
        vecMulVec (u + (Complex.I ^ (k : ℕ)) • v) (star (u + (Complex.I ^ (k : ℕ)) • v)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_four, vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, Pi.star_apply, star_add, star_smul, smul_eq_mul, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one, RCLike.star_def,
    Complex.conj_I, map_pow]
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [map_one]
  ring_nf
  have h4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have h6 : Complex.I ^ 6 = -1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, h2]; norm_num
  have h9 : Complex.I ^ 9 = Complex.I := by
    rw [show 9 = 2 * 4 + 1 from rfl, pow_succ, pow_mul, h2]; norm_num
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  rw [h2, h3, h4, h6, h9]
  ring

lemma eq_of_psd {c e : Type} [Fintype c] [DecidableEq c] [Fintype e] [DecidableEq e]
    (N M : MatrixMap c e ℂ) (h : ∀ P : Matrix c c ℂ, P.PosSemidef → N P = M P) : N = M := by
  have hv : ∀ u v : c → ℂ, N (vecMulVec u (star v)) = M (vecMulVec u (star v)) := by
    intro u v
    have h4 := congrArg N (polarization u v)
    have h4' := congrArg M (polarization u v)
    simp only [map_smul, map_sum] at h4 h4'
    have : (4 : ℂ) • N (vecMulVec u (star v)) = (4 : ℂ) • M (vecMulVec u (star v)) := by
      rw [h4, h4']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h _ (posSemidef_vecMulVec_self_star _)]
    exact smul_right_injective _ (by norm_num) this
  refine LinearMap.ext fun X => ?_
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single i j (1 : ℂ) = vecMulVec (Pi.single i 1) (star (Pi.single j 1)) := by
    ext k l
    simp [Matrix.single_apply, vecMulVec_apply, Pi.single_apply]
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl] <;> aesop
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, hs, hv]

lemma eq_of_density {c e : Type} [Fintype c] [DecidableEq c] [Fintype e] [DecidableEq e]
    (N M : MatrixMap c e ℂ) (h : ∀ τ : Matrix c c ℂ, IsDensity τ → N τ = M τ) : N = M := by
  refine eq_of_psd N M fun P hP => ?_
  by_cases h0 : P.trace = 0
  · rw [(hP.trace_eq_zero_iff).mp h0, map_zero, map_zero]
  · set t : ℝ := P.trace.re
    have ht : P.trace = (t : ℂ) := Complex.ext (by simp [t])
      (by simpa [t] using (Complex.nonneg_iff.mp hP.trace_nonneg).2.symm)
    have ht0 : (t : ℂ) ≠ 0 := ht ▸ h0
    have htpos : 0 ≤ t := by
      have := hP.trace_nonneg
      rw [ht] at this; exact_mod_cast this
    have hd : IsDensity (((t⁻¹ : ℝ) : ℂ) • P) := by
      refine ⟨hP.smul (by exact_mod_cast inv_nonneg.mpr htpos), ?_⟩
      rw [Matrix.trace_smul, ht, smul_eq_mul, Complex.ofReal_inv, inv_mul_cancel₀ ht0]
    have hP' : P = (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • P) := by
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ ht0, one_smul]
    have e1 : N P = (t : ℂ) • N (((t⁻¹ : ℝ) : ℂ) • P) := by
      rw [← map_smul]; exact congrArg N hP'
    have e2 : M P = (t : ℂ) • M (((t⁻¹ : ℝ) : ℂ) • P) := by
      rw [← map_smul]; exact congrArg M hP'
    rw [e1, e2, h _ hd]

lemma kron_one_density {c : Type} [Fintype c] [DecidableEq c] (τ : Matrix c c ℂ)
    (hτ : IsDensity τ) : IsDensity ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ τ) :=
  ⟨Matrix.PosSemidef.one.kronecker hτ.1, by rw [Matrix.trace_kronecker, hτ.2]; simp⟩

lemma idTensor_kron {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (E : MatrixMap B C ℂ) (X : Matrix A A ℂ)
    (Y : Matrix B B ℂ) : idTensor A E (X ⊗ₖ Y) = X ⊗ₖ E Y := by
  unfold idTensor
  rw [MatrixMap.kron_map_of_kron_state]
  rfl

end AmortChanDivP5

open AmortChanDivP5 in
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] (D : DivFamily) (hD : IsGenDiv D)
    (hSF : IsStronglyFaithful D) (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    amortD D N M = 0 ↔ N = M := by
  have hself : ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ), IsDensity ρ →
      D d ρ ρ = 0 := fun d _ _ ρ hρ => (hSF d ρ ρ hρ hρ).mpr rfl
  constructor
  · intro h
    refine eq_of_density N M fun τ hτ => ?_
    have hρ := kron_one_density τ hτ
    have hle : D (Fin (0 + 1) × b) (idTensor (Fin (0 + 1)) N ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ τ))
        (idTensor (Fin (0 + 1)) M ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ τ)) -
        D (Fin (0 + 1) × a) ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ τ)
          ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ τ) ≤ 0 :=
      h ▸ le_iSup_of_le 0 (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le ⟨hρ, hρ⟩ le_rfl)))
    rw [hself _ _ hρ, sub_zero] at hle
    have hNd := density_map _ (idTensor_isCPTP (Fin 1) N hN) _ hρ
    have hMd := density_map _ (idTensor_isCPTP (Fin 1) M hM) _ hρ
    have hge := one_le_D D hD _ _ hNd hMd
    rw [hself _ _ one_density] at hge
    have heq := (hSF _ _ _ hNd hMd).mp (le_antisymm hle hge)
    rw [idTensor_kron, idTensor_kron] at heq
    ext i j
    have := congrFun (congrFun heq (0, i)) (0, j)
    simpa [Matrix.kroneckerMap_apply] using this
  · rintro rfl
    refine le_antisymm (iSup_le fun k => iSup_le fun ρ => iSup_le fun σ => iSup_le fun hρσ => ?_) ?_
    · exact sub_nonpos_of_le' _ _
        (hD.1 _ _ _ (idTensor_isCPTP _ N hN) ρ σ hρσ.1 hρσ.2) (hD.2 _ ρ σ hρσ.1 hρσ.2)
    · obtain ⟨ρ, hρ⟩ := exists_density (Fin (0 + 1) × a)
      refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le ρ (le_iSup_of_le ρ
        (le_iSup_of_le ⟨hρ, hρ⟩ le_rfl))))
      rw [hself _ _ hρ, hself _ _ (density_map _ (idTensor_isCPTP _ N hN) ρ hρ), sub_zero]
