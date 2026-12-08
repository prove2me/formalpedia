-- Prove2me | solution 1 for FiniteEnergyPlane.diskJet1_congr_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:15:23.589163+00:00
-- url     : https://prove2.me/submissions/cb4f20ce-841c-4cf2-86c7-2ed346bd2100

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The `L⁴` 1-jet only depends on the values on the open unit disk. -/
theorem solution (f g : ℂ → V 1) (h : Set.EqOn f g (ball 0 1)) :
    diskJet1 f = diskJet1 g := by
  have key : ∀ {X : Type} [NormedAddCommGroup X] (f g : ℂ → X), f =ᵐ[diskMeasure] g →
      diskLpOrZero f = diskLpOrZero g := by
    intro X _ f g hfg
    unfold diskLpOrZero
    by_cases hf : MemLp f 4 diskMeasure
    · have hg : MemLp g 4 diskMeasure := hf.ae_eq hfg
      rw [dif_pos hf, dif_pos hg]
      exact MemLp.toLp_congr hf hg hfg
    · have hg : ¬ MemLp g 4 diskMeasure := fun hg => hf (hg.ae_eq hfg.symm)
      rw [dif_neg hf, dif_neg hg]
  have h0 : f =ᵐ[diskMeasure] g := ae_restrict_of_forall_mem measurableSet_ball h
  have h1 : iteratedFDeriv ℝ 1 f =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 g := by
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
    have he : f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) h
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ he 1).eq_of_nhds
  unfold diskJet1
  rw [key f g h0, key _ _ h1]


