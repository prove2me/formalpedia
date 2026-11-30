-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.listOp_wordSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:47:17.42292+00:00
-- url     : https://prove2.me/submissions/9b2e63c5-c02b-4dc0-9daf-3c40d0c180b1

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Theorems.hex_9c.hex_8f.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_add
import Theorems.hex_52.hex_70.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_smul
import Theorems.hex_2c.hex_9e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_zero
import Theorems.hex_67.hex_c0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordSum_cons
import Theorems.hex_95.hex_f9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_wordSum
import Theorems.hex_fc.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_listOp
import Theorems.hex_cc.hex_f5.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_append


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
theorem _root_.solution {v : E} (hv : h.IsSmoothVector π v) (l : List 𝔤) :
    ∀ L : List (ℂ × List 𝔤),
      h.listOp π l (h.wordSum π L v) = h.wordSum π (L.map fun p => (p.1, l ++ p.2)) v
  | [] => h.listOp_zero π l
  | p :: L => by
    rw [wordSum_cons, h.listOp_add π ((h.smoothVectors π).smul_mem p.1 (h.isSmoothVector_listOp π hv p.2))
      (h.isSmoothVector_wordSum π hv L), h.listOp_smul π (h.isSmoothVector_listOp π hv p.2),
      ← listOp_append, solution hv l L, List.map_cons, wordSum_cons]
end GroundTheory.Automorphic.IsExpLieAlgebra
