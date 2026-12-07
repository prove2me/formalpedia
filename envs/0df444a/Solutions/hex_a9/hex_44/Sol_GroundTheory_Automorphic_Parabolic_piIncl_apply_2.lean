-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.piIncl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:34.565024+00:00
-- url     : https://prove2.me/submissions/2882dddb-f203-41d7-bdef-590a8c05798c

import Mathlib
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GL (Fin n) F) V} {ρ : Representation ℂ (GL (Fin n) F) U}
  {ω : GL (Fin n) F → ℂ}
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [TopologicalSpace F]
theorem solution (m : ℕ) (i : Fin m) (x : V) : piIncl π m i x = Pi.single i x := by 
  rfl
