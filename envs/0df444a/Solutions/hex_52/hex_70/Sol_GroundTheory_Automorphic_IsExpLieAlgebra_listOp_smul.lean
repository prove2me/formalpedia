-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.listOp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:47.27505+00:00
-- url     : https://prove2.me/submissions/bfdf8d7a-3a79-486d-b2a0-4b1efe05ce68

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Theorems.hex_fc.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_listOp
import Theorems.hex_8d.hex_41.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_cons


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {v : E} (hv : h.IsSmoothVector π v) (c : ℂ) :
    ∀ L : List 𝔤, h.listOp π L (c • v) = c • h.listOp π L v
  | [] => rfl
  | X :: L => by
    rw [listOp_cons, listOp_cons, solution hv c L, h.derivOp_smul π (h.isSmoothVector_listOp π hv L)]
end GroundTheory.Automorphic.IsExpLieAlgebra
