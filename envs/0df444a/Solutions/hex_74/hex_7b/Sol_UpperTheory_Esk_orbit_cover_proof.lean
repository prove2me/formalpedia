-- Prove2me | solution 1 for UpperTheory.Esk.orbit_cover_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:50.252358+00:00
-- url     : https://prove2.me/submissions/f0bc248c-a398-4376-8c2f-8cd07fd981b1

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreBis
import Definitions.hex_75.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_OrbitCoverProof
import Theorems.hex_80.hex_30.Thm_UpperTheory_Esk_OrbitCoverLemmas_exists_cut
import Theorems.hex_05.hex_bf.Thm_UpperTheory_Esk_OrbitCoverLemmas_cover
import Theorems.hex_61.hex_d5.Thm_UpperTheory_Reformulated_B_Qf46_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.C2 := by
  intro G Y _ _ _ _
  exact ⟨fun hm u hu h0 hpos hs => UpperTheory.Esk.OrbitCoverLemmas.exists_cut hm u hu h0 hpos hs,
    fun μ hP b hb S hS hc => UpperTheory.Esk.OrbitCoverLemmas.cover μ hP b hb S hS hc⟩
end UpperTheory.Esk
