-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.negative_first_moment_tails_vanish
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:08:38.463698+00:00
-- url     : https://prove2.me/submissions/eab812fe-41ba-447d-8cd3-23d225bb5afb

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-1 : ℝ)) ν) :
    Tendsto (fun n : ℕ => ∫ y in Iic (-(n+1 : ℝ)), |y| ∂ν) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ => Iic (-(n+1 : ℝ))) := by
    intro a b hab; apply Iic_subset_Iic.2; have : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hempty : (⋂ n : ℕ, Iic (-(n+1 : ℝ))) = ∅ := by
    ext y; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-y)
    exact ⟨n, by linarith⟩
  have h := tendsto_setIntegral_of_antitone (μ := ν) (f := fun y : ℝ => |y|)
    (fun n => measurableSet_Iic) hanti ⟨0, by simpa using hm⟩
  rw [hempty, Measure.restrict_empty, integral_zero_measure] at h
  exact h

