-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofL2Summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:43:41.248346+00:00
-- url     : https://prove2.me/submissions/00702c21-242e-45d1-a30a-8630bb63caf3

import Mathlib
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents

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
    (ofL2Summand V hV hirr).carrier = summandCuspForms V := rfl
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
