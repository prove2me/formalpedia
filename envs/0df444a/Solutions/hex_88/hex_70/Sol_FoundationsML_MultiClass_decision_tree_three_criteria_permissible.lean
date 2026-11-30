-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_three_criteria_permissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:46.214842+00:00
-- url     : https://prove2.me/submissions/1d511fe7-21ce-4474-88a0-6845f0123a71

import Mathlib

theorem solution :
    ((∀ x ∈ Set.Icc (0:ℝ) 1, 4 * x * (1 - x) = 4 * (1 - x) * (1 - (1 - x))) ∧
      4 * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 ∧ 4 * (0:ℝ) * (1 - 0) = 0 ∧ 4 * (1:ℝ) * (1 - 1) = 0 ∧
      ConcaveOn ℝ (Set.Icc 0 1) (fun q : ℝ => 4 * q * (1 - q))) ∧
    ((∀ x ∈ Set.Icc (0:ℝ) 1, -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) =
        -(1 - x) * Real.logb 2 (1 - x) - (1 - (1 - x)) * Real.logb 2 (1 - (1 - x))) ∧
      -(1 / 2 : ℝ) * Real.logb 2 (1 / 2) - (1 - 1 / 2) * Real.logb 2 (1 - 1 / 2) = 1 ∧
      -(0:ℝ) * Real.logb 2 0 - (1 - 0) * Real.logb 2 (1 - 0) = 0 ∧
      -(1:ℝ) * Real.logb 2 1 - (1 - 1) * Real.logb 2 (1 - 1) = 0 ∧
      ConcaveOn ℝ (Set.Icc 0 1)
        (fun q : ℝ => -q * Real.logb 2 q - (1 - q) * Real.logb 2 (1 - q))) ∧
    ((∀ x ∈ Set.Icc (0:ℝ) 1, 2 * Real.sqrt (x * (1 - x)) =
        2 * Real.sqrt ((1 - x) * (1 - (1 - x)))) ∧
      2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 ∧ 2 * Real.sqrt ((0:ℝ) * (1 - 0)) = 0 ∧
      2 * Real.sqrt ((1:ℝ) * (1 - 1)) = 0 ∧
      ConcaveOn ℝ (Set.Icc 0 1) (fun q : ℝ => 2 * Real.sqrt (q * (1 - q)))) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- concavity of q(1-q)
  have hquad : ConcaveOn ℝ (Set.Icc 0 1) (fun q : ℝ => q * (1 - q)) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  refine ⟨⟨fun x _ => by ring, by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · have := hquad.smul (show (0:ℝ) ≤ 4 by norm_num)
    refine this.congr fun q _ => ?_
    simp only [smul_eq_mul]; ring
  · have hfun : (fun q : ℝ => -q * Real.logb 2 q - (1 - q) * Real.logb 2 (1 - q)) =
        fun q => (Real.log 2)⁻¹ * Real.binEntropy q := by
      funext q
      simp only [Real.binEntropy, Real.logb, Real.log_inv]
      field_simp
      ring
    have hv : ∀ q : ℝ, -q * Real.logb 2 q - (1 - q) * Real.logb 2 (1 - q) =
        (Real.log 2)⁻¹ * Real.binEntropy q := fun q => congrFun hfun q
    refine ⟨fun x _ => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv, hv, Real.binEntropy_one_sub]
    · rw [hv, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
      field_simp
    · rw [hv, Real.binEntropy_zero, mul_zero]
    · rw [hv, Real.binEntropy_one, mul_zero]
    · rw [hfun]
      have := Real.strictConcave_binEntropy.concaveOn.smul
        (show (0:ℝ) ≤ (Real.log 2)⁻¹ by positivity)
      exact this.congr fun q _ => by simp only [smul_eq_mul]
  · refine ⟨fun x _ => by ring_nf, ?_, by simp, by simp, ?_⟩
    · rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    · set f : ℝ → ℝ := fun q => q * (1 - q) with hf
      have hcont : Continuous f := by rw [hf]; fun_prop
      have hpc : IsPreconnected (f '' Set.Icc 0 1) :=
        isPreconnected_Icc.image _ hcont.continuousOn
      have hcv : Convex ℝ (f '' Set.Icc 0 1) :=
        (isPreconnected_iff_ordConnected.1 hpc).convex
      have hsub : f '' Set.Icc 0 1 ⊆ Set.Ici 0 := by
        rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
        simp only [Set.mem_Ici, hf]
        nlinarith
      have hg : ConcaveOn ℝ (f '' Set.Icc 0 1) Real.sqrt :=
        Real.strictConcaveOn_sqrt.concaveOn.subset hsub hcv
      have hmono : MonotoneOn Real.sqrt (f '' Set.Icc 0 1) :=
        fun a _ b _ h => Real.sqrt_le_sqrt h
      have hcomp := (hg.comp hquad hmono).smul (show (0:ℝ) ≤ 2 by norm_num)
      exact hcomp.congr fun q _ => by simp only [smul_eq_mul, Function.comp, hf]
