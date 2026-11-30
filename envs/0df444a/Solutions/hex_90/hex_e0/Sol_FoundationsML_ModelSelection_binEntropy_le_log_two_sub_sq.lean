-- Prove2me | solution 1 for FoundationsML.ModelSelection.binEntropy_le_log_two_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:16:54.556431+00:00
-- url     : https://prove2.me/submissions/8168fa07-c326-4aa5-bbec-e57c48e08b2f

import Mathlib

open Real

namespace FoundationsML.ModelSelection.ENTAux

/-- `log(1+x) - log(1-x) ≥ 2x` for `0 ≤ x < 1`. -/
lemma artanh_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : 2 * x ≤ log (1 + x) - log (1 - x) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1)
  have := sum_le_hasSum (Finset.range 1) (fun j _ => by positivity) hs
  simpa using this

/-- `g(p) = H(p) + 2(p - 1/2)^2` is antitone on `[1/2, 1]`. -/
lemma anti : AntitoneOn (fun p => binEntropy p + 2 * (p - 2⁻¹) ^ 2) (Set.Icc 2⁻¹ 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact (binEntropy_continuous.add (by fun_prop)).continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    obtain ⟨a, b⟩ := hp
    exact ((differentiableAt_binEntropy (by linarith) (by linarith)).add
      (by fun_prop)).differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    obtain ⟨a, b⟩ := hp
    have hd : HasDerivAt (fun p => binEntropy p + 2 * (p - 2⁻¹) ^ 2)
        ((log (1 - p) - log p) + 2 * (2 * (p - 2⁻¹) ^ 1 * 1)) p := by
      refine (hasDerivAt_binEntropy (by linarith) (by linarith)).add ?_
      exact (((hasDerivAt_id p).sub_const 2⁻¹).pow 2).const_mul 2
    rw [hd.deriv]
    have := artanh_ge (2 * p - 1) (by linarith) (by linarith)
    have e1 : 1 + (2 * p - 1) = 2 * p := by ring
    have e2 : 1 - (2 * p - 1) = 2 * (1 - p) := by ring
    rw [e1, e2, Real.log_mul (by norm_num) (by linarith),
      Real.log_mul (by norm_num) (by linarith)] at this
    nlinarith

end FoundationsML.ModelSelection.ENTAux

theorem solution (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy p ≤ Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by
  obtain ⟨h0, h1⟩ := hp
  have hhalf : Real.binEntropy 2⁻¹ = Real.log 2 := Real.binEntropy_eq_log_two.2 rfl
  rcases le_total 2⁻¹ p with h | h
  · have := FoundationsML.ModelSelection.ENTAux.anti ⟨le_rfl, by norm_num⟩ ⟨h, h1⟩ h
    simp only [sub_self, hhalf] at this
    norm_num at this ⊢; linarith
  · -- symmetry `H(p) = H(1 - p)`
    have hs : Real.binEntropy p = Real.binEntropy (1 - p) := (Real.binEntropy_one_sub p).symm
    have := FoundationsML.ModelSelection.ENTAux.anti ⟨le_rfl, by norm_num⟩
      ⟨by linarith, by linarith⟩ (show 2⁻¹ ≤ 1 - p by linarith)
    simp only [sub_self, hhalf] at this
    rw [hs]; norm_num at this ⊢; nlinarith
