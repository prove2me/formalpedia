-- Prove2me | solution 1 for LiCriterion.XiGrowth.exists_kernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:07.238937+00:00
-- url     : https://prove2.me/submissions/65ff38ff-d1df-4d6a-9d43-4199583431c5

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_evenKernel_sub 0
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨R, hR⟩ := eventually_atTop.1 hc
  set R' : ℝ := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  -- bound on the compact piece `[1, R']`
  have hcompact : IsCompact (Icc (1:ℝ) R') := isCompact_Icc
  have hcont : ContinuousOn (fun x : ℝ => evenKernel 0 x - 1) (Icc (1:ℝ) R') := by
    refine ContinuousOn.sub ?_ continuousOn_const
    exact (continuousOn_evenKernel 0).mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨max (max c 0) (max (M * rexp (p * R')) 0) + 1, p, by positivity, hp, ?_⟩
  intro x hx1
  set C := max (max c 0) (max (M * rexp (p * R')) 0) + 1 with hC
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rcases le_or_gt x R' with hle | hgt
  · -- compact range: use the sup bound, paying `exp (p R')`
    have h1 : |evenKernel 0 x - 1| ≤ M := by simpa using hM x ⟨hx1, hle⟩
    have h2 : M * rexp (p * R') * rexp (-(p * x)) ≤ C * rexp (-(p * x)) := by
      have : M * rexp (p * R') ≤ C := by
        have := le_max_left (M * rexp (p * R')) 0
        have h' := le_max_right (max c 0) (max (M * rexp (p * R')) 0)
        simp only [hC]; linarith [le_trans this h']
      exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos _))
    refine le_trans (le_trans h1 ?_) h2
    have hexp : (1:ℝ) ≤ rexp (p * R') * rexp (-(p * x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    nlinarith [le_trans (abs_nonneg _) h1, Real.exp_pos (p * R'), Real.exp_pos (-(p*x))]
  · -- tail: use the `atTop` bound
    have hxR : R ≤ x := le_trans (le_max_left R 1) (le_of_lt hgt)
    have h1 : ‖evenKernel 0 x - 1‖ ≤ c * ‖rexp (-p * x)‖ := by simpa using hR x hxR
    have h2 : c ≤ C := by
      have := le_max_left c 0
      have h' := le_max_left (max c 0) (max (M * rexp (p * R')) 0)
      simp only [hC]; linarith [le_trans this h']
    have hnorm : ‖rexp (-p * x)‖ = rexp (-(p * x)) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring_nf
    rw [Real.norm_eq_abs, hnorm] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _)))
end LiCriterion.XiGrowth
