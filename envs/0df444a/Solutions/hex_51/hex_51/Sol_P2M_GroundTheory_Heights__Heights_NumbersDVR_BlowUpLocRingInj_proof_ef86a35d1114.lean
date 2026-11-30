-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocRingInj_proof_ef86a35d1114
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:28:59.951289+00:00
-- url     : https://prove2.me/submissions/85c45d8f-5b48-4083-8a1b-d225e27b89ad

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Theorems.hex_0d.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_le_of_blowUpLocRing_le_a818cb0f536d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BlowUpLocRingInj
theorem _root_.solution : BlowUpLocRingInj.Statement.{u} := by
  intro R _ K _ ι J P _ u Q Q' hQ hQh hQr hQle hQ' hQ'h hQ'r hQ'le heq
  exact le_antisymm (le_of_blowUpLocRing_le hQ hQh hQr hQle hQ'le heq.ge)
    (le_of_blowUpLocRing_le hQ' hQ'h hQ'r hQ'le hQle heq.le)
end BlowUpLocRingInj
end GroundTheory.Heights₂.Heights.NumbersDVR
