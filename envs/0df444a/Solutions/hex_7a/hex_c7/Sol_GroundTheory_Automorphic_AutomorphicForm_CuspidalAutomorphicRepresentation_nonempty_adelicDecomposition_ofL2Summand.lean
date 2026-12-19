-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition_ofL2Summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:43:58.897071+00:00
-- url     : https://prove2.me/submissions/cc4e7c6d-eaad-492c-aff7-56d0b2ffd602

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Theorems.hex_f4.hex_0a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRep_nonempty_adelicDecomposition
import Theorems.hex_98.hex_81.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_nonempty_adelicDecomposition
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_nonempty_adelicDecomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
open CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
variable {μ : Measure (Reduction.normOneGL K n)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) :
    Nonempty (AdelicDecomposition (ofL2Summand V hV hirr).toModule) :=
  (ofL2Summand V hV hirr).nonempty_adelicDecomposition
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
