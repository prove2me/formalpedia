-- Prove2me | solution 2 for GroundTheory.Automorphic.mem_fixedVectors_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:33.203479+00:00
-- url     : https://prove2.me/submissions/ab05417a-2745-4f1d-aa61-34f799798ee6

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_f8.hex_61.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StabilizerOf
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)
variable {ρ}
theorem solution {H : Subgroup G} {v : V} :
    v ∈ fixedVectors ρ H ↔ H ≤ stabilizerOf ρ v := by 
  exact Iff.rfl
