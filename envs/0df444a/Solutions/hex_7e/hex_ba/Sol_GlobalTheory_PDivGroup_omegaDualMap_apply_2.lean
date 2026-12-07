-- Prove2me | solution 2 for GlobalTheory.PDivGroup.omegaDualMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:27.863875+00:00
-- url     : https://prove2.me/submissions/691253b7-979f-4b41-85c8-55c7a8b7a97f

import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
open GlobalTheory
open PDiv
open GlobalTheory.PDivGroup
attribute [instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
variable (G H K : PDivGroup p O)
variable [Fact p.Prime]
variable {G H K}
theorem solution (f : G ⟶ H) :
    omegaDualMap G H f = omegaMap H.dual G.dual (dualHom G H f) := by 
  rfl
