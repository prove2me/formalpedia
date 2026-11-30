-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.isSmoothVector_wordSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:41.586742+00:00
-- url     : https://prove2.me/submissions/38b2233e-0221-48bb-a8d7-38b950834999

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Theorems.hex_fc.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_listOp
import Theorems.hex_1b.hex_2c.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_zero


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
theorem _root_.solution {v : E} (hv : h.IsSmoothVector π v) :
    ∀ L : List (ℂ × List 𝔤), h.IsSmoothVector π (h.wordSum π L v)
  | [] => h.isSmoothVector_zero π
  | p :: L => (h.smoothVectors π).add_mem ((h.smoothVectors π).smul_mem p.1
      (h.isSmoothVector_listOp π hv p.2)) (solution hv L)
end GroundTheory.Automorphic.IsExpLieAlgebra
