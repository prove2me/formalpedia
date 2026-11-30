-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:57:43.772133+00:00
-- url     : https://prove2.me/submissions/44ea0149-9012-460d-a662-f9f6fb504f82

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {E : Type*} (H : Subgroup G) {γ : G}
    (hH : H ≤ Subgroup.centralizer {γ}) (f : G → E) (x : G) :
    conjOrbitFun H hH f (mk H x) = f (x⁻¹ * γ * x) :=
  rfl
end GroundTheory.Automorphic.RightCosetSpace
