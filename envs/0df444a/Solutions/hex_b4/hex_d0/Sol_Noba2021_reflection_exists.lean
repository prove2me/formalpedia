-- Prove2me | solution 1 for Noba2021.reflection_exists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:55:02.6391+00:00
-- url     : https://prove2.me/submissions/27c7baa1-7a13-41f4-82e2-d8089ba8fca0

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fd.hex_50.Thm_Noba2021_Bridges_positiveBarrierExistence
import Theorems.hex_55.hex_6a.Thm_Noba2021_Bridges_zeroBarrierExistence
import Theorems.hex_26.hex_5e.Thm_Noba2021_Bridges_barrierUniqueness
import Theorems.hex_0b.hex_fe.Thm_Noba2021_Bridges_selectedBarrierSpecification
import Mathlib
open Noba2021 MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a x : ℝ) (ha : Eligible M a) :
    IsBarrier M a x (barrier M a x) ∧ ∀ π : Policy Ω, IsBarrier M a x π →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, π.L t ω = (barrier M a x).L t ω ∧
        π.R t ω = (barrier M a x).R t ω := by
  have hex : ∃ π : Policy Ω, IsBarrier M a x π := by
    rcases ha with hp | ⟨rfl,hbv⟩
    · exact Noba2021.Bridges.positiveBarrierExistence M a x hp
    · exact Noba2021.Bridges.zeroBarrierExistence M x hbv
  have h := Noba2021.Bridges.selectedBarrierSpecification M a x hex
  refine ⟨h,fun π hπ => ?_⟩
  have ha0 : 0 ≤ a := ha.elim (fun h => h.le) (fun h => h.1.symm.le)
  exact Noba2021.Bridges.barrierUniqueness M a x ha0 π (barrier M a x) hπ h
