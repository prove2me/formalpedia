-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.hasDerivAt_wordSum_expG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:16:42.279734+00:00
-- url     : https://prove2.me/submissions/4a7fb7f1-9918-47de-9b08-c3f825a90a3d

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Theorems.hex_8a.hex_55.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasDerivAt_wordOp_expG
import Theorems.hex_35.hex_e8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_eq_wordOp
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add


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
variable [CompleteSpace E]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (hπ : ∀ g, ‖π g‖ ≤ 1) {w : E} (hw : h.IsSmoothVector π w) (X : 𝔤) :
    ∀ L : List (ℂ × List 𝔤), HasDerivAt (fun s : ℝ => h.wordSum π L (π (h.expG (s • X)) w))
      (h.wordSum π L (h.derivOp π X w)) 0
  | [] => hasDerivAt_const _ _
  | p :: L => by
    have h1 : HasDerivAt (fun s : ℝ => h.listOp π p.2 (π (h.expG (s • X)) w))
        (h.listOp π p.2 (h.derivOp π X w)) 0 := by
      have e : (fun s : ℝ => h.listOp π p.2 (π (h.expG (s • X)) w)) =
          fun s => h.wordOp π (fun i : Fin p.2.length => p.2[i]) (π (h.expG (s • X)) w) :=
        funext fun s => h.listOp_eq_wordOp π _ _
      rw [e, h.listOp_eq_wordOp π]
      exact h.hasDerivAt_wordOp_expG π hπ hw X _
    exact (h1.const_smul p.1).add (solution hπ hw X L)
end GroundTheory.Automorphic.IsExpLieAlgebra
