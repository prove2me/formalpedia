-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicKappaLemmas.p2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:24:46.893559+00:00
-- url     : https://prove2.me/submissions/d84a0c29-f804-4859-925d-ddc917a895ee

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof
import Theorems.hex_9f.hex_eb.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_nsq
import Theorems.hex_12.hex_8d.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_pos_den
import Theorems.hex_7f.hex_c8.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_kap_of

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicKappaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.HyperbolicKappaLemmas
theorem _root_.solution (z : P) : kap z z = 1 := by
  have h : 0 < z.1.im * z.1.im := mul_self_pos.mpr z.2
  rw [kap_of h, div_eq_one_iff_eq (pos_den h).ne', nsq]
  ring
end UpperTheory.Esk.HyperbolicKappaLemmas
