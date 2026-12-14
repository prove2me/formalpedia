-- Prove2me | solution 1 for WernerNondistill.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T13:04:18.735989+00:00
-- url     : https://prove2.me/submissions/8554bbe9-009d-41ee-8bff-beadddad4ba9

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew

open Matrix

open WernerNondistill

set_option linter.unusedSectionVars false

namespace P2M_8278a63b

lemma rank_factor {H : Type} [Fintype H] [DecidableEq H] (Z : Matrix H H ℂ) :
    ∃ G : Matrix H (Fin Z.rank) ℂ, ∃ C : Matrix (Fin Z.rank) H ℂ, Z = Z * G * C := by
  let R := LinearMap.range Z.mulVecLin
  let b : Module.Basis (Fin (Module.finrank ℂ R)) ℂ R := Module.finBasis ℂ R
  have hpre : ∀ i, ∃ g : H → ℂ, Z *ᵥ g = (b i : H → ℂ) := fun i => by
    obtain ⟨g, hg⟩ := LinearMap.mem_range.mp (b i).2
    exact ⟨g, hg⟩
  choose g hg using hpre
  have hcol : ∀ q, (fun p => Z p q) ∈ R := fun q =>
    ⟨Pi.single q 1, by ext p; simp [Matrix.mulVec_single]⟩
  refine ⟨Matrix.of (fun p i => g i p), Matrix.of (fun i q => b.repr ⟨_, hcol q⟩ i), ?_⟩
  ext p q
  have h1 := b.sum_repr ⟨_, hcol q⟩
  have h2 := congrArg (fun v : R => (v : H → ℂ) p) h1
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h2
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [← h2]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h3 := congrFun (hg i) p
  simp only [Matrix.mulVec, dotProduct] at h3
  rw [h3, mul_comm]

lemma factor_small (r : ℕ) (hr : r ≤ 2) (M : Matrix (Fin r) (Fin r) ℂ) (hM : Mᵀ = M) :
    ∃ ℓ m : Fin r → ℂ, ∀ i j, M i j = ℓ i * m j + m i * ℓ j := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact ⟨0, 0, fun i => i.elim0⟩
  · refine ⟨fun _ => 1, fun _ => M 0 0 / 2, fun i j => ?_⟩
    fin_cases i; fin_cases j; simp; try ring
  · have hsym : M 1 0 = M 0 1 := by
      have := congrFun (congrFun hM 0) 1
      simpa [Matrix.transpose_apply] using this
    by_cases hα : M 0 0 = 0
    · refine ⟨![0, 1], ![M 0 1, M 1 1 / 2], fun i j => ?_⟩
      fin_cases i <;> fin_cases j
      · simp [hα]
      · simp
      · simp [hsym]
      · simp; try ring
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (M 0 1 ^ 2 - M 0 0 * M 1 1)
      set t := (M 0 1 + s) / M 0 0 with ht_def
      have hαt : M 0 0 * t = M 0 1 + s := by rw [ht_def]; field_simp
      have key : M 0 0 * (M 0 0 * t ^ 2 - 2 * M 0 1 * t + M 1 1) = 0 := by
        have e : M 0 0 * (M 0 0 * t ^ 2 - 2 * M 0 1 * t + M 1 1) =
            (M 0 0 * t) ^ 2 - 2 * M 0 1 * (M 0 0 * t) + M 0 0 * M 1 1 := by ring
        rw [e, hαt]; linear_combination (-1 : ℂ) * hs
      have ht : M 0 0 * t ^ 2 - 2 * M 0 1 * t + M 1 1 = 0 := (mul_eq_zero.mp key).resolve_left hα
      refine ⟨![1, t], ![M 0 0 / 2, M 0 1 - t * M 0 0 / 2], fun i j => ?_⟩
      fin_cases i <;> fin_cases j
      · simp; try ring
      · simp; try ring
      · simp [hsym]; try ring
      · simp; linear_combination ht

lemma sym_factor {H : Type} [Fintype H] [DecidableEq H] (Z : Matrix H H ℂ) (hZ : Zᵀ = Z)
    (hrank : Z.rank ≤ 2) : ∃ a b : H → ℂ, ∀ p q, Z p q = a p * b q + b p * a q := by
  obtain ⟨G, C, hGC⟩ := rank_factor Z
  have h1 : Z = Cᵀ * Gᵀ * Z := by
    have := congrArg Matrix.transpose hGC
    rw [hZ, Matrix.transpose_mul, Matrix.transpose_mul, hZ] at this
    rw [Matrix.mul_assoc]; exact this
  have h2 : Z = Cᵀ * (Gᵀ * Z * G) * C := by
    calc Z = Cᵀ * Gᵀ * Z := h1
      _ = Cᵀ * Gᵀ * (Z * G * C) := by rw [← hGC]
      _ = Cᵀ * (Gᵀ * Z * G) * C := by simp only [Matrix.mul_assoc]
  set M := Gᵀ * Z * G with hM_def
  have hM : Mᵀ = M := by
    rw [hM_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZ,
      Matrix.mul_assoc]
  obtain ⟨ℓ, m, hℓm⟩ := factor_small _ hrank M hM
  refine ⟨fun p => ∑ i, C i p * ℓ i, fun p => ∑ i, C i p * m i, fun p q => ?_⟩
  have h3 : Z p q = (Cᵀ * M * C) p q := congrFun (congrFun h2 p) q
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hℓm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

section comp

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma flipU_mulVec (w : (U × V) × (U × V) → ℂ) (p : (U × V) × (U × V)) :
    (flipU U V *ᵥ w) p = w ((p.2.1, p.1.2), (p.1.1, p.2.2)) := by
  simp only [Matrix.mulVec, dotProduct, flipU, Matrix.of_apply]
  rw [Fintype.sum_eq_single ((p.2.1, p.1.2), (p.1.1, p.2.2))]
  · simp
  · intro q hq
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2, h3, h4⟩
    apply hq
    obtain ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩ := q
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl

lemma flipV_mulVec (w : (U × V) × (U × V) → ℂ) (p : (U × V) × (U × V)) :
    (flipV U V *ᵥ w) p = w ((p.1.1, p.2.2), (p.2.1, p.1.2)) := by
  simp only [Matrix.mulVec, dotProduct, flipV, Matrix.of_apply]
  rw [Fintype.sum_eq_single ((p.1.1, p.2.2), (p.2.1, p.1.2))]
  · simp
  · intro q hq
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2, h3, h4⟩
    apply hq
    obtain ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩ := q
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl

lemma Paa_mulVec (w : (U × V) × (U × V) → ℂ) (p : (U × V) × (U × V)) :
    (Paa U V *ᵥ w) p = (1 / 4) * (w p - w ((p.1.1, p.2.2), (p.2.1, p.1.2))
      - w ((p.2.1, p.1.2), (p.1.1, p.2.2)) + w ((p.2.1, p.2.2), (p.1.1, p.1.2))) := by
  unfold Paa
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, flipU_mulVec, flipV_mulVec, smul_eq_mul]
  ring

lemma sum_nested (f : (U × V) × (U × V) → ℂ) :
    ∑ p, f p = ∑ u1, ∑ v1, ∑ u2, ∑ v2, f ((u1, v1), (u2, v2)) := by
  simp only [Fintype.sum_prod_type]

lemma T_u (a b : U × V → ℂ) :
    ∑ u1, ∑ v1, ∑ u2, ∑ v2, a (u1, v1) * b (u2, v2) *
        (starRingEnd ℂ (a (u1, v2)) * starRingEnd ℂ (b (u2, v1))) =
      ∑ u1, ∑ u2, (∑ v, a (u1, v) * starRingEnd ℂ (b (u2, v))) *
        starRingEnd ℂ (∑ v, a (u1, v) * starRingEnd ℂ (b (u2, v))) := by
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u1 _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v1 _ =>
    Finset.sum_congr rfl (fun v2 _ => ?_)))
  ring

lemma T_v (a b : U × V → ℂ) :
    ∑ u1, ∑ v1, ∑ u2, ∑ v2, a (u1, v1) * b (u2, v2) *
        (starRingEnd ℂ (b (u1, v2)) * starRingEnd ℂ (a (u2, v1))) =
      ∑ v1, ∑ v2, (∑ u, a (u, v1) * starRingEnd ℂ (b (u, v2))) *
        starRingEnd ℂ (∑ u, a (u, v1) * starRingEnd ℂ (b (u, v2))) := by
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v1 _ => ?_)
  have : ∀ u1 : U, ∑ u2 : U, ∑ v2 : V, a (u1, v1) * b (u2, v2) *
        (starRingEnd ℂ (b (u1, v2)) * starRingEnd ℂ (a (u2, v1))) =
      ∑ v2 : V, ∑ u2 : U, a (u1, v1) * b (u2, v2) *
        (starRingEnd ℂ (b (u1, v2)) * starRingEnd ℂ (a (u2, v1))) := fun u1 => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun u1 _ => this u1), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v2 _ => Finset.sum_congr rfl (fun u1 _ =>
    Finset.sum_congr rfl (fun u2 _ => ?_)))
  ring

lemma main_ineq (a b : U × V → ℂ) (Z : Matrix (U × V) (U × V) ℂ)
    (hZ : ∀ x y, Z x y = a x * b y + b x * a y) :
    vecNormSq (Paa U V *ᵥ coeffVec Z) ≤ 1 / 2 * frobSq Z := by
  set X : (U × V) × (U × V) → ℂ := fun p => Z p.1 p.2 with hX
  set σ : (U × V) × (U × V) → (U × V) × (U × V) := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
    with hσ
  have hP : ∀ p, (Paa U V *ᵥ coeffVec Z) p = (1 / 2 : ℂ) * (X p - X (σ p)) := by
    intro p
    rw [Paa_mulVec]
    simp only [coeffVec, hX, hσ, hZ]
    ring
  have hinv : Function.Involutive σ := fun p => rfl
  have hswap : ∑ p, ‖X (σ p)‖ ^ 2 = ∑ p, ‖X p‖ ^ 2 :=
    Equiv.sum_comp hinv.toPerm (fun p => ‖X p‖ ^ 2)
  have hnorm : ∀ x y : ℂ, ‖(1 / 2 : ℂ) * (x - y)‖ ^ 2 =
      (1 / 4) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * starRingEnd ℂ y).re) := by
    intro x y
    rw [norm_mul, mul_pow, Complex.sq_norm (x - y), Complex.normSq_sub, Complex.sq_norm x,
      Complex.sq_norm y]
    norm_num
    try ring
  have hfrob : frobSq Z = ∑ p, ‖X p‖ ^ 2 := by
    simp only [frobSq, hX]
    exact (Fintype.sum_prod_type' (fun a b => ‖Z a b‖ ^ 2)).symm
  have hvec : vecNormSq (Paa U V *ᵥ coeffVec Z) = (1 / 4) * (2 * ∑ p, ‖X p‖ ^ 2 -
      2 * (∑ p, X p * starRingEnd ℂ (X (σ p))).re) := by
    simp only [vecNormSq, hP, hnorm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, Complex.re_sum,
      ← Finset.mul_sum]
    ring
  have hexp : ∑ p, X p * starRingEnd ℂ (X (σ p)) =
      (∑ u1, ∑ v1, ∑ u2, ∑ v2, a (u1, v1) * b (u2, v2) *
        (starRingEnd ℂ (a (u1, v2)) * starRingEnd ℂ (b (u2, v1)))) +
      (∑ u1, ∑ v1, ∑ u2, ∑ v2, a (u1, v1) * b (u2, v2) *
        (starRingEnd ℂ (b (u1, v2)) * starRingEnd ℂ (a (u2, v1)))) +
      (∑ u1, ∑ v1, ∑ u2, ∑ v2, b (u1, v1) * a (u2, v2) *
        (starRingEnd ℂ (a (u1, v2)) * starRingEnd ℂ (b (u2, v1)))) +
      (∑ u1, ∑ v1, ∑ u2, ∑ v2, b (u1, v1) * a (u2, v2) *
        (starRingEnd ℂ (b (u1, v2)) * starRingEnd ℂ (a (u2, v1)))) := by
    rw [sum_nested]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun v1 _ =>
      Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v2 _ => ?_))))
    simp only [hX, hσ, hZ, map_add, map_mul]
    ring
  have hre : ∀ z : ℂ, 0 ≤ (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj]; simp [Complex.normSq_nonneg]
  have hΦ : 0 ≤ (∑ p, X p * starRingEnd ℂ (X (σ p))).re := by
    rw [hexp, T_u a b, T_v a b, T_v b a, T_u b a]
    simp only [Complex.add_re, Complex.re_sum]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hre _))
  rw [hvec, hfrob]
  linarith

end comp

end P2M_8278a63b

open P2M_8278a63b in
theorem solution {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (Z : Matrix (U × V) (U × V) ℂ) (hZ : Zᵀ = Z) (hrank : Z.rank ≤ 2) :
    vecNormSq (Paa U V *ᵥ coeffVec Z) ≤ 1 / 2 * frobSq Z := by
  obtain ⟨a, b, hab⟩ := sym_factor Z hZ hrank
  exact main_ineq a b Z hab
