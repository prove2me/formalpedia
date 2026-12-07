-- Prove2me | solution 2 for GroundTheory.Automorphic.GLnLocal.mem_standardLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:26:51.839854+00:00
-- url     : https://prove2.me/submissions/4c2aa15e-1c96-45f8-b362-11af2531e924

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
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
open ValuativeRel Topology Filter Set
open scoped Pointwise Matrix
open GroundTheory.Automorphic.GLnLocal
variable (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
theorem solution {v : Fin n → F} : v ∈ standardLattice F n ↔ ∀ i, v i ∈ 𝒪[F] := by 
  exact Iff.rfl
