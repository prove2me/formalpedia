-- Prove2me | solution 2 for GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:42:29.858011+00:00
-- url     : https://prove2.me/submissions/8d102f4e-c1aa-4f97-ae07-38eb2b86d42a

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]
theorem solution {E : Type*} (H : Subgroup G) {γ : G}
    (hH : H ≤ Subgroup.centralizer {γ}) (f : G → E) (x : G) :
    conjOrbitFun H hH f (mk H x) = f (x⁻¹ * γ * x) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
