-- Prove2me | solution 1 for GlobalTheory.ExtField.log_ordFrac_eq_neg_log_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:56.47329+00:00
-- url     : https://prove2.me/submissions/720bc506-97db-4604-9d1d-186e252f8334

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Theorems.hex_3e.hex_ea.Thm_GlobalTheory_ExtField_ordFrac_eq_valuation_inv_of_isLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing IsDedekindDomain TensorProduct Pointwise
universe u v
open GlobalTheory
open GlobalTheory.ExtField
variable {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] (P : HeightOneSpectrum S)
  (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra S A]
  [IsLocalization.AtPrime A P.asIdeal] [Algebra A L] [IsScalarTower S A L] [IsFractionRing A L]
namespace GlobalTheory.ExtField
theorem _root_.solution (x : L) :
    WithZero.log (Ring.ordFrac A x) = -WithZero.log (P.valuation L x) := by
  rw [ordFrac_eq_valuation_inv_of_isLocalization P A, WithZero.log_inv]
end GlobalTheory.ExtField
