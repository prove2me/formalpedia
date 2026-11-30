-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.listOp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:33:55.785102+00:00
-- url     : https://prove2.me/submissions/24f5c7c3-5aee-4f0a-9d7a-f8d1d53abecc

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
theorem _root_.solution {v w : E} (hv : h.IsSmoothVector π v) (hw : h.IsSmoothVector π w) :
    ∀ L : List 𝔤, h.listOp π L (v + w) = h.listOp π L v + h.listOp π L w
  | [] => rfl
  | X :: L => by
    rw [listOp_cons, listOp_cons, listOp_cons, solution hv hw L,
      h.derivOp_add π (h.isSmoothVector_listOp π hv L) (h.isSmoothVector_listOp π hw L)]
end GroundTheory.Automorphic.IsExpLieAlgebra
