-- Prove2me | solution 1 for CertRandQROM.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:19:40.597077+00:00
-- url     : https://prove2.me/submissions/00419b46-00db-4ab2-889e-582636f9d09b

import Mathlib
import Definitions.hex_af.hex_3a.Def_CertRandQROM_queryNorm
import Definitions.hex_bb.hex_5e.Def_CertRandQROM_flipOn

set_option linter.unusedSectionVars false

open CertRandQROM

section helpers
variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

private lemma phase_apply' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) (p : U × W) :
    phaseOracle h ψ p = (if h p.1 then -1 else 1) * ψ p := rfl

private lemma phase_sub' (h : U → Bool) (ψ φ : EuclideanSpace ℂ (U × W)) :
    phaseOracle h ψ - phaseOracle h φ = phaseOracle h (ψ - φ) := by
  ext p
  simp only [PiLp.sub_apply, phase_apply']
  ring

private lemma norm_phase' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [phase_apply', norm_mul]
  split_ifs <;> simp

private lemma sqrt_sum_le_sum_sqrt' {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  calc Real.sqrt (∑ i ∈ s, f i) = Real.sqrt (∑ i ∈ s, (Real.sqrt (f i)) ^ 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Real.sq_sqrt (hf i hi)]
    _ ≤ Real.sqrt ((∑ i ∈ s, Real.sqrt (f i)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _))
    _ = ∑ i ∈ s, Real.sqrt (f i) :=
        Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))

private lemma norm_phase_diff' (h h' : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ - phaseOracle h' ψ‖ ≤
      2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u),
        Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
  set D := Finset.univ.filter (fun u => h u ≠ h' u) with hD
  have hsq : ‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2 =
      4 * ∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => h u ≠ h' u)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ (h u ≠ h' u)),
        ∑ a : W, ‖(phaseOracle h ψ - phaseOracle h' ψ) (u, a)‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      apply Finset.sum_eq_zero
      intro a _
      simp [phase_apply', hu]
    rw [h0, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have e : (phaseOracle h ψ - phaseOracle h' ψ) (u, a) =
        ((if h u then -1 else 1) - (if h' u then -1 else 1)) * ψ (u, a) := by
      simp only [PiLp.sub_apply, phase_apply']
      ring
    rw [e, norm_mul, mul_pow]
    congr 1
    cases hh : h u <;> cases hh' : h' u <;> simp_all <;> norm_num
  have hS : ∀ u ∈ D, 0 ≤ ∑ a : W, ‖ψ (u, a)‖ ^ 2 :=
    fun u _ => Finset.sum_nonneg (fun a _ => by positivity)
  calc ‖phaseOracle h ψ - phaseOracle h' ψ‖
      = Real.sqrt (‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 2 * Real.sqrt (∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        rw [hsq, Real.sqrt_mul (by norm_num)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ u ∈ D, Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        gcongr
        exact sqrt_sum_le_sum_sqrt' D _ hS

end helpers


private theorem swapping_lemma {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h h' : U → Bool) (j : ℕ)
    (hj : j ≤ Q) :
    ‖A.state h j - A.state h' j‖ ≤
      2 * ∑ j' ∈ Finset.range j,
        ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
  induction j with
  | zero => simp [QueryAlg.state]
  | succ k ih =>
    have hk : k < Q := hj
    have ih' := ih (le_of_lt hk)
    have e1 : A.state h (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h (A.state h k)) := by
      simp [QueryAlg.state, hk]
    have e2 : A.state h' (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h' (A.state h' k)) := by
      simp [QueryAlg.state, hk]
    rw [e1, e2, ← map_sub, LinearIsometryEquiv.norm_map]
    have hstep : ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ ≤
        2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u := by
      have := norm_phase_diff' h h' (A.state h k)
      simpa [queryNorm] using this
    have hiso : ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ =
        ‖A.state h k - A.state h' k‖ := by
      rw [phase_sub', norm_phase']
    calc ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h' k)‖
        ≤ ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ +
          ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u +
          2 * ∑ j' ∈ Finset.range k,
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [hiso]
          exact add_le_add hstep ih'
      _ = 2 * ∑ j' ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [Finset.sum_range_succ]
          ring


private lemma qn_eq_norm {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (j : ℕ) (u : U) :
    queryNorm A h j u = ‖(WithLp.toLp 2 (fun a : W => A.state h j (u, a)) : EuclideanSpace ℂ W)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private lemma restrict_le {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (ψ φ : EuclideanSpace ℂ (U × W)) (u : U) :
    ‖(WithLp.toLp 2 (fun a : W => ψ (u, a)) : EuclideanSpace ℂ W) -
      (WithLp.toLp 2 (fun a : W => φ (u, a)) : EuclideanSpace ℂ W)‖ ≤ ‖ψ - φ‖ := by
  have hsq : ‖(WithLp.toLp 2 (fun a : W => ψ (u, a)) : EuclideanSpace ℂ W) -
      (WithLp.toLp 2 (fun a : W => φ (u, a)) : EuclideanSpace ℂ W)‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have e : ∀ a : W, ‖((WithLp.toLp 2 (fun a : W => ψ (u, a)) : EuclideanSpace ℂ W) -
        (WithLp.toLp 2 (fun a : W => φ (u, a)) : EuclideanSpace ℂ W)) a‖ ^ 2 =
        ‖(ψ - φ) (u, a)‖ ^ 2 := fun a => rfl
    simp only [e]
    exact Finset.single_le_sum (f := fun x => ∑ a : W, ‖(ψ - φ) (x, a)‖ ^ 2)
      (fun x _ => Finset.sum_nonneg (fun a _ => by positivity)) (Finset.mem_univ u)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

private theorem local_stability {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h h' : U → Bool) (j : ℕ)
    (hj : j < Q) (u : U) :
    |queryNorm A h j u - queryNorm A h' j u| ≤
      2 * ∑ j' ∈ Finset.range j,
        ∑ u' ∈ Finset.univ.filter (fun u' => h u' ≠ h' u'), queryNorm A h j' u' := by
  rw [qn_eq_norm A h j u, qn_eq_norm A h' j u]
  calc _ ≤ _ := abs_norm_sub_norm_le _ _
    _ ≤ ‖A.state h j - A.state h' j‖ := restrict_le _ _ u
    _ ≤ _ := swapping_lemma A h h' j (le_of_lt hj)


private lemma flip_filter {U : Type} [Fintype U] [DecidableEq U] (h : U → Bool) (X : Finset U) :
    Finset.univ.filter (fun u' => h u' ≠ flipOn h X u') = X := by
  ext u'
  by_cases hu : u' ∈ X <;> simp [flipOn, hu]

theorem solution {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (X : Finset U) (u : U) :
    |totalQueryNorm A h u - totalQueryNorm A (flipOn h X) u| ≤
      2 * (Q : ℝ) * ∑ u' ∈ X, totalQueryNorm A h u' := by
  unfold totalQueryNorm
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range Q, (queryNorm A h j u - queryNorm A (flipOn h X) j u)|
      ≤ ∑ j ∈ Finset.range Q, |queryNorm A h j u - queryNorm A (flipOn h X) j u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range Q, 2 * ∑ u' ∈ X, ∑ j' ∈ Finset.range Q, queryNorm A h j' u' := by
        apply Finset.sum_le_sum
        intro j hj
        have hjQ : j < Q := Finset.mem_range.1 hj
        have hloc := local_stability A h (flipOn h X) j hjQ u
        rw [flip_filter] at hloc
        refine hloc.trans ?_
        gcongr 2 * ?_
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro u' _
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (le_of_lt hjQ))
        intro i _ _
        exact Real.sqrt_nonneg _
    _ = 2 * (Q : ℝ) * ∑ u' ∈ X, ∑ j' ∈ Finset.range Q, queryNorm A h j' u' := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
