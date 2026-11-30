-- Prove2me | solution 1 for UpperTheory.Esk.hyperbolic_kappa_properties_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:31:04.823126+00:00
-- url     : https://prove2.me/submissions/8a41b8ad-d06e-4d3a-89c2-32c1bbb6833c

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof
import Theorems.hex_f0.hex_4c.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p1
import Theorems.hex_7e.hex_c1.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p2
import Theorems.hex_fd.hex_c8.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p3
import Theorems.hex_3a.hex_92.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p4
import Theorems.hex_b0.hex_be.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p5
import Theorems.hex_c5.hex_49.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
namespace UpperTheory.Esk
theorem _root_.solution : B1c := by
  unfold B1c
  exact ⟨HyperbolicKappaLemmas.p1, HyperbolicKappaLemmas.p2, HyperbolicKappaLemmas.p3, HyperbolicKappaLemmas.p4, HyperbolicKappaLemmas.p5, HyperbolicKappaLemmas.p6⟩
end UpperTheory.Esk
