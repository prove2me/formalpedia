-- Prove2me | solution 2 for GlobalTheory.mem_prodLpLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:06.249277+00:00
-- url     : https://prove2.me/submissions/d2526163-bb7f-4a8e-a7f6-0dab028916c0

import Mathlib
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module Submodule Set
open GlobalTheory
noncomputable section
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] (L : Submodule ℤ E) (L' : Submodule ℤ E')
theorem solution {x : WithLp 2 (E × E')} :
    x ∈ prodLpLattice L L' ↔ x.fst ∈ L ∧ x.snd ∈ L' := by 
  exact Iff.rfl
