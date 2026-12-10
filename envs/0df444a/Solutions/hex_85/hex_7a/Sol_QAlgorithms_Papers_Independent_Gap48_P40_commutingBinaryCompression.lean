-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P40.commutingBinaryCompression
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:44:31.087269+00:00
-- url     : https://prove2.me/submissions/6d58eb86-0c5f-4540-bcb2-643b15ad5b40

import Theorems.hex_ca.hex_32.Thm_QAlgorithms_Papers_Independent_Gap48_P40_distanceSpectralFloor
import Theorems.hex_f5.hex_14.Thm_QAlgorithms_Papers_Independent_Gap48_P40_relativeEntropy_pinch_le
import Theorems.hex_42.hex_cb.Thm_Real_sum_mul_log_div_leq

/-! Binary compression by spectral pinching and a two-outcome stochastic map. -/

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Topology Matrix.Norms.L2Operator
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)
open QAlgorithms.Papers.Independent.Information100.P50 (IsUINorm)
open QAlgorithms.Papers.Independent.Information100.P44 (Mat)
open QAlgorithms.Papers.Independent.Gap48.P40

-- The conjugation and interpolation lemmas are adapted from fizzyinc3’s proof of
-- P40.minimumMonotone, Prove2Me submission 1f4bc855-b766-42cf-bce4-7bb11b04c628.
section RotatedCalculus

open Matrix Polynomial

variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

private def rotated_conjugation (W : Matrix X K ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    Matrix K K ℂ →ₐ[ℝ] Matrix X X ℂ where
  toFun M := W * M * Wᴴ
  map_one' := by rw [Matrix.mul_one, h2]
  map_mul' M N := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
  map_zero' := by simp
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h2]

omit [Fintype X] [DecidableEq X] in
private lemma rotated_hermitian (W : Matrix X K ℂ) (d : K → ℝ) :
    (W * diagonal (fun k => (d k : ℂ)) * Wᴴ).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 3
  funext k
  simp

private lemma rotated_cfc (W : Matrix X K ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) (d : K → ℝ)
    (f : ℝ → ℝ) :
    cfc f (W * diagonal (fun k => (d k : ℂ)) * Wᴴ) =
      W * diagonal (fun k => (f (d k) : ℂ)) * Wᴴ := by
  have hσ := rotated_hermitian W d
  set σ := W * diagonal (fun k => (d k : ℂ)) * Wᴴ with hσdef
  set s : Finset ℝ := Finset.univ.image d ∪ Finset.univ.image hσ.eigenvalues with hs
  set p : ℝ[X] := Lagrange.interpolate s id f with hpdef
  have hp : ∀ x ∈ s, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) hx
  rw [cfc_congr (g := fun x => p.eval x) (fun x hx => (hp x ?_).symm),
    cfc_polynomial p σ hσ.isSelfAdjoint]
  · have : σ = rotated_conjugation W h1 h2 (diagonalAlgHom ℝ (fun k => (d k : ℂ))) := rfl
    rw [this, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
    change W * (diagonalAlgHom ℝ ((aeval fun k => (d k : ℂ)) p)) * Wᴴ = _
    congr 2
    change diagonal _ = _
    congr 1
    funext k
    rw [Polynomial.aeval_pi_apply₂]
    rw [show ((d k : ℂ)) = algebraMap ℝ ℂ (d k) from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hp _ (by simp [hs])]
    rfl
  · rw [hσ.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hs]

end RotatedCalculus

open Matrix in
private theorem rotated_diagonal_entropy {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (p q : Fin d → ℝ)
    (hfin : relativeEntropy
      ((U : Mat d) * diagonal (fun i => (p i : ℂ)) * (U : Mat d)ᴴ)
      ((U : Mat d) * diagonal (fun i => (q i : ℂ)) * (U : Mat d)ᴴ) ≠ ⊤) :
    (∀ i, q i = 0 → p i = 0) ∧
    relativeEntropy
      ((U : Mat d) * diagonal (fun i => (p i : ℂ)) * (U : Mat d)ᴴ)
      ((U : Mat d) * diagonal (fun i => (q i : ℂ)) * (U : Mat d)ᴴ) =
      ((∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) : ℝ) : EReal) := by
  classical
  let W : Mat d := U
  have h1 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  let A := W * diagonal (fun i => (p i : ℂ)) * Wᴴ
  let B := W * diagonal (fun i => (q i : ℂ)) * Wᴴ
  have hs : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported A B := by
    by_contra h
    exact hfin (by change relativeEntropy A B = ⊤; rw [relativeEntropy, if_neg h])
  constructor
  · intro i hi
    let v : Fin d → ℂ := Pi.single i 1
    have apply_diag (a : Fin d → ℝ) :
        (W * diagonal (fun j => (a j : ℂ)) * Wᴴ) *ᵥ (W *ᵥ v) =
        W *ᵥ (diagonal (fun j => (a j : ℂ)) *ᵥ v) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]
    have hq : diagonal (fun j => (q j : ℂ)) *ᵥ v = 0 := by
      funext j
      by_cases h : j = i
      · subst j
        simp [mulVec_diagonal, hi]
      · simp [mulVec_diagonal, v, Pi.single_eq_of_ne h]
    have hv : W *ᵥ v ∈ LinearMap.ker B.mulVecLin := by
      change (W * diagonal (fun j => (q j : ℂ)) * Wᴴ) *ᵥ (W *ᵥ v) = 0
      rw [apply_diag q, hq, mulVec_zero]
    have hp := hs hv
    change (W * diagonal (fun j => (p j : ℂ)) * Wᴴ) *ᵥ (W *ᵥ v) = 0 at hp
    rw [apply_diag p] at hp
    have hp' := congrArg (fun z => Wᴴ *ᵥ z) hp
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.one_mul, mulVec_zero] at hp'
    have entry := congrFun hp' i
    simpa [mulVec_diagonal, v] using entry
  · change relativeEntropy A B = _
    rw [relativeEntropy, if_pos hs]
    have tr (M : Mat d) : (W * M * Wᴴ).trace = M.trace := by
      rw [trace_mul_cycle, h1, Matrix.one_mul]
    have prod (M K : Mat d) : (W * M * Wᴴ) * (W * K * Wᴴ) = W * (M * K) * Wᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, h1, Matrix.one_mul]
    dsimp only [A, B]
    rw [rotated_cfc W h1 h2, rotated_cfc W h1 h2, prod, trace_sub, tr, tr,
      diagonal_mul_diagonal, trace_diagonal, trace_diagonal, Complex.sub_re,
      Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by simp [Complex.mul_re])

private lemma cfc_real_diagonal {X : Type*} [Fintype X] [DecidableEq X] (d : X → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  simpa using (rotated_cfc (1 : Matrix X X ℂ) (by simp) (by simp) d f)

-- The next two diagonal calculations follow fizzyinc3’s proof of P40.diagonalEquality,
-- submission 450ce880-d4b0-422d-92d9-5214ed360a72.
private lemma relativeEntropy_supported_diagonal {X : Type*} [Fintype X] [DecidableEq X] (p q : X → ℝ)
    (hpq : ∀ i, q i = 0 → p i = 0) :
    QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
      (Matrix.diagonal (fun j => (p j : ℂ))) (Matrix.diagonal (fun j => (q j : ℂ))) =
      ((∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) : ℝ) : EReal) := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
  rw [if_pos]
  · rw [cfc_real_diagonal, cfc_real_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_sub,
      Matrix.trace_diagonal, Matrix.trace_diagonal, Complex.sub_re, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  · intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    funext i
    have := congrFun hv i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this ⊢
    rcases mul_eq_zero.mp this with h | h
    · rw [hpq i (by exact_mod_cast h)]; simp
    · rw [h, mul_zero]

private lemma density_diagonal {X : Type*} [Fintype X] [DecidableEq X] (m : X → ℝ)
    (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) :
    IsDensityMatrix (Matrix.diagonal (fun j => (m j : ℂ))) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i => by simpa using h0 i), ?_⟩
  rw [Matrix.trace_diagonal]; exact_mod_cast h1


-- The pinching argument adapts Alien60’s proof of P40.commutingMinimum,
-- submission 97078836-b755-4295-bca2-8966c5c8e0c5.
private theorem spectralProbabilities {d : ℕ} (N : Mat d → ℝ) (hN : IsUINorm N)
    (ρ σ : Mat d) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hfin : relativeEntropy ρ σ ≠ ⊤) :
    ∃ p q : Fin d → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧
      N (ρ - σ) = N (Matrix.diagonal (fun i => ((p i - q i : ℝ) : ℂ))) ∧
      (∀ i, q i = 0 → p i = 0) ∧
      ((∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) : ℝ) : EReal) ≤
        relativeEntropy ρ σ := by
  have hH : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  let U := hH.eigenvectorUnitary
  let W : Mat d := U
  have hU₁ : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hU₂ : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  have hspectral : ρ - σ = W * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Wᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hdiag : Wᴴ * (ρ - σ) * W = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have h := congrArg (fun M => Wᴴ * M * W) hspectral
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₁, Matrix.one_mul, Matrix.mul_assoc,
      hU₁, Matrix.mul_one]
  let weights (A : Mat d) (i : Fin d) : ℝ := ((Wᴴ * A * W) i i).re
  have prop (A : Mat d) (hA : IsDensityMatrix A) :
      (∀ i, 0 ≤ weights A i) ∧ (∀ i, (Wᴴ * A * W) i i = (weights A i : ℂ)) ∧
      (∑ i, weights A i) = 1 := by
    have hY := hA.1.conjTranspose_mul_mul_same W
    refine ⟨fun i => (Complex.nonneg_iff.mp (hY.diag_nonneg (i := i))).1, ?_, ?_⟩
    · intro i
      apply Complex.ext
      · rfl
      · exact (Complex.nonneg_iff.mp (hY.diag_nonneg (i := i))).2.symm
    · have htr : (Wᴴ * A * W).trace = 1 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₂, Matrix.one_mul, hA.2]
      simpa [weights, Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re htr
  let p := weights ρ
  let q := weights σ
  obtain ⟨hp, hp', hsp⟩ := prop ρ hρ
  obtain ⟨hq, hq', hsq⟩ := prop σ hσ
  have hdifference :
      Wᴴ * (ρ - σ) * W = Matrix.diagonal (fun i => ((p i - q i : ℝ) : ℂ)) := by
    rw [hdiag]
    congr 1
    funext i
    have h := congrFun (congrFun hdiag i) i
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      hp', hq'] at h
    simpa only [p, q, Complex.ofReal_sub] using h.symm
  have hNΔ : N (ρ - σ) = N (Matrix.diagonal (fun i => ((p i - q i : ℝ) : ℂ))) := by
    rw [← hdifference]
    exact (hN.2.2.2.2 (star U) U (ρ - σ)).symm
  have hpinch := relativeEntropy_pinch_le U ρ σ hρ hσ
  change relativeEntropy
      (W * Matrix.diagonal (fun i => (Wᴴ * ρ * W) i i) * Wᴴ)
      (W * Matrix.diagonal (fun i => (Wᴴ * σ * W) i i) * Wᴴ) ≤ _ at hpinch
  simp only [hp', hq'] at hpinch
  obtain ⟨hsupp, he⟩ := rotated_diagonal_entropy U p q (ne_top_of_lt (lt_of_le_of_lt hpinch
    (lt_top_iff_ne_top.mpr hfin)))
  exact ⟨p, q, hp, hq, hsp, hsq, hNΔ, hsupp, he ▸ hpinch⟩

private theorem diagonal_rescaled_le_positive_mass {d : ℕ} (hd : 2 ≤ d)
    (N : Mat d → ℝ) (hN : IsUINorm N) (p q : Fin d → ℝ)
    (hmass : ∑ i, p i = ∑ i, q i) :
    rescaled N (Matrix.diagonal (fun i => (p i : ℂ)) -
      Matrix.diagonal (fun i => (q i : ℂ))) ≤ ∑ i, max (p i - q i) 0 := by
  classical
  let a := fun i => max (p i - q i) 0
  let b := fun i => max (q i - p i) 0
  let v := ∑ i, a i
  have ha i : 0 ≤ a i := le_max_right _ _
  have hb i : 0 ≤ b i := le_max_right _ _
  have hab i : a i - b i = p i - q i := by
    dsimp [a, b]
    rcases le_total (p i) (q i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have hba : ∑ i, b i = v := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hab i)
    simp only [Finset.sum_sub_distrib, hmass, sub_self, sub_eq_zero] at h
    exact h.symm
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ => ha i
  change _ ≤ v
  rcases hv.eq_or_lt with hz | hpos
  · have hza := (Fintype.sum_eq_zero_iff_of_nonneg ha).mp hz.symm
    have hzb := (Fintype.sum_eq_zero_iff_of_nonneg hb).mp (hba.trans hz.symm)
    have hpq : p = q := funext fun i => by
      apply sub_eq_zero.mp
      simpa only [hza, hzb, Pi.zero_apply, sub_self] using (hab i).symm
    rw [hpq, sub_self, rescaled, (hN.2.1 _).mpr rfl, zero_div]
    exact hv
  let A : Mat d := Matrix.diagonal fun i => ((a i / v : ℝ) : ℂ)
  let B : Mat d := Matrix.diagonal fun i => ((b i / v : ℝ) : ℂ)
  have hA : IsDensityMatrix A :=
    density_diagonal _ (fun i => div_nonneg (ha i) hv)
      (by rw [← Finset.sum_div]; exact div_self hpos.ne')
  have hB : IsDensityMatrix B :=
    density_diagonal _ (fun i => div_nonneg (hb i) hv)
      (by rw [← Finset.sum_div, hba, div_self hpos.ne'])
  have hunit : rescaled N (A - B) ≤ 1 := by
    simpa using distanceSpectralFloor hd N hN A B hA hB 0 (by simpa using hB.1)
  have hdiff : Matrix.diagonal (fun i => (p i : ℂ)) - Matrix.diagonal (fun i => (q i : ℂ)) =
      (v : ℂ) • (A - B) := by
    rw [Matrix.diagonal_sub, show A - B = _ from Matrix.diagonal_sub _ _, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    norm_cast
    rw [← sub_div, hab i]
    field_simp
  rw [hdiff, rescaled, hN.2.2.2.1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv,
    mul_div_assoc]
  simpa [rescaled] using mul_le_mul_of_nonneg_left hunit hv

private def compressionDivergence (a b : ℝ) := a * Real.log a - a * Real.log b

private lemma compression_div_formula {a b : ℝ} (hs : b = 0 → a = 0) :
    a * Real.log (a / b) = compressionDivergence a b := by
  by_cases ha : a = 0
  · simp [ha, compressionDivergence]
  · have hb : b ≠ 0 := fun h => ha (hs h)
    rw [Real.log_div ha hb, compressionDivergence, mul_sub]

private lemma compression_weighted_branch {d : ℕ} (p q w : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, q i = 0 → p i = 0) :
    ((∑ i, w i * q i) = 0 → (∑ i, w i * p i) = 0) ∧
    compressionDivergence (∑ i, w i * p i) (∑ i, w i * q i) ≤
      ∑ i, w i * compressionDivergence (p i) (q i) := by
  have hqa : ∀ i ∈ Finset.univ, 0 ≤ w i * q i := fun i _ => mul_nonneg (hw i) (hq i)
  have hpa : ∀ i ∈ Finset.univ, 0 ≤ w i * p i := fun i _ => mul_nonneg (hw i) (hp i)
  have hker : ∀ i ∈ Finset.univ, w i * q i = 0 → w i * p i = 0 := by
    intro i _ hi
    rcases mul_eq_zero.mp hi with h | h
    · simp [h]
    · simp [hs i h]
  have htot : (∑ i, w i * q i) = 0 → (∑ i, w i * p i) = 0 := by
    intro h
    exact Finset.sum_eq_zero fun i hi => hker i hi ((Finset.sum_eq_zero_iff_of_nonneg hqa).mp h i hi)
  refine ⟨htot, ?_⟩
  rw [← compression_div_formula htot]
  refine (Real.sum_mul_log_div_leq (s := Finset.univ) (a := fun i => w i * p i)
    (b := fun i => w i * q i) hpa hqa hker).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  by_cases hwi : w i = 0
  · simp [hwi]
  rw [mul_div_mul_left _ _ hwi, mul_assoc, compression_div_formula (hs i)]

private theorem compressClassicalBinary {d : ℕ} (p q : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1)
    (hsupp : ∀ i, q i = 0 → p i = 0)
    (x : ℝ) (hx : 0 < x) (hxv : x ≤ ∑ i, max (p i - q i) 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r + x ≤ 1 ∧
      relativeEntropy
        (Matrix.diagonal ![((r + x : ℝ) : ℂ), ((1 - r - x : ℝ) : ℂ)])
        (Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)]) ≤
        ((∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) : ℝ) : EReal) := by
  classical
  let v := ∑ i, max (p i - q i) 0
  have hv : 0 < v := hx.trans_le hxv
  let w (i : Fin d) := if q i < p i then x / v else 0
  have hw0 (i) : 0 ≤ w i := by
    dsimp [w]; split <;> first | exact div_nonneg hx.le hv.le | exact le_rfl
  have hw1 (i) : w i ≤ 1 := by
    dsimp [w]; split <;> first | exact (div_le_one hv).mpr hxv | norm_num
  let c (i : Fin d) := 1 - w i
  have hc0 (i) : 0 ≤ c i := sub_nonneg.mpr (hw1 i)
  let r := ∑ i, w i * q i
  have hwΔ : (∑ i, w i * p i) - r = x := by
    change (∑ i, w i * p i) - (∑ i, w i * q i) = x
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, (x / v) * max (p i - q i) 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : q i < p i
        · rw [max_eq_left (sub_nonneg.mpr hi.le)]
          simp [w, hi, mul_sub]
        · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
          simp [w, hi]
      _ = x := by rw [← Finset.mul_sum]; exact div_mul_cancel₀ x hv.ne'
  have hwp : (∑ i, w i * p i) = r + x := by linarith
  have hcp : (∑ i, c i * p i) = 1 - r - x := by
    simp_rw [c, sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hpsum, hwp]; ring
  have hcq : (∑ i, c i * q i) = 1 - r := by
    simp_rw [c, sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hqsum]
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hq i)
  have hrx : r + x ≤ 1 := by
    have hn : 0 ≤ ∑ i, c i * p i := Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hp i)
    linarith
  obtain ⟨hws, hwd⟩ := compression_weighted_branch p q w hp hq hw0 hsupp
  obtain ⟨hcs, hcd⟩ := compression_weighted_branch p q c hp hq hc0 hsupp
  change (r = 0 → _) at hws
  change compressionDivergence _ r ≤ _ at hwd
  rw [hwp] at hws hwd
  rw [hcp, hcq] at hcs hcd
  have hadd := add_le_add hwd hcd
  rw [← Finset.sum_add_distrib] at hadd
  have hbound : compressionDivergence (r + x) r + compressionDivergence (1 - r - x) (1 - r) ≤
      ∑ i, compressionDivergence (p i) (q i) := by
    apply hadd.trans_eq
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    ring
  let p₂ : Fin 2 → ℝ := ![r + x, 1 - r - x]
  let q₂ : Fin 2 → ℝ := ![r, 1 - r]
  have hsup2 : ∀ i, q₂ i = 0 → p₂ i = 0 := by
    intro i
    fin_cases i
    · exact hws
    · exact hcs
  have hp2 : Matrix.diagonal ![((r + x : ℝ) : ℂ), ((1 - r - x : ℝ) : ℂ)] =
      Matrix.diagonal (fun i => (p₂ i : ℂ)) := by
    congr 1; funext i; fin_cases i <;> rfl
  have hq2 : Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)] =
      Matrix.diagonal (fun i => (q₂ i : ℂ)) := by
    congr 1; funext i; fin_cases i <;> rfl
  refine ⟨r, hr, hrx, ?_⟩
  rw [hp2, hq2, relativeEntropy_supported_diagonal p₂ q₂ hsup2]
  simp only [EReal.coe_le_coe_iff, Fin.sum_univ_two, p₂, q₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact hbound

theorem solution {d : ℕ} (hd : 2 ≤ d)
    (N : Mat d → ℝ) (hN : IsUINorm N)
    (rho sigma : Mat d) (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hcomm : rho * sigma = sigma * rho) (x : ℝ)
    (hx : x = rescaled N (rho - sigma)) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r + x ≤ 1 ∧
      relativeEntropy
        (Matrix.diagonal ![((r + x : ℝ) : ℂ), ((1 - r - x : ℝ) : ℂ)])
        (Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)]) ≤
        relativeEntropy rho sigma := by
  -- Pinching in the difference eigenbasis also works for noncommuting states.
  clear hcomm
  by_cases htop : relativeEntropy rho sigma = ⊤
  · exact ⟨0, le_rfl, by simpa using hx1.le, htop ▸ le_top⟩
  obtain ⟨p, q, hp, hq, hp1, hq1, hdist, hsupp, hent⟩ :=
    spectralProbabilities N hN rho sigma hrho hsigma htop
  have hdiag : Matrix.diagonal (fun i => (p i : ℂ)) - Matrix.diagonal (fun i => (q i : ℂ)) =
      Matrix.diagonal (fun i => ((p i - q i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_sub]
    congr 1
    funext i
    simp
  have hxv : x ≤ ∑ i, max (p i - q i) 0 := by
    have h := diagonal_rescaled_le_positive_mass hd N hN p q (hp1.trans hq1.symm)
    simpa only [hx, hdiag, rescaled, hdist] using h
  obtain ⟨r, hr, hrx, hbinary⟩ :=
    compressClassicalBinary p q hp hq hp1 hq1 hsupp x hx0 hxv
  exact ⟨r, hr, hrx, hbinary.trans hent⟩

end
