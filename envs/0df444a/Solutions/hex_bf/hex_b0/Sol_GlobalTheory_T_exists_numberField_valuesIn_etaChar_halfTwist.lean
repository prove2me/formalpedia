-- Prove2me | solution 1 for GlobalTheory.T.exists_numberField_valuesIn_etaChar_halfTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:06.59714+00:00
-- url     : https://prove2.me/submissions/b78073b8-912e-4bcd-a56d-d8f988c3db13

import Mathlib
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNumberFieldValuesInEtaCharHalfTwist
import Mathlib
import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_13.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_AlgValsFinMain
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_5b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNumberFieldValuesInEtaCharHalfTwistStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_c6.Thm_GlobalTheory_EtaValsNumberField_etaVals


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (χ : HChar H.E), IsEtaT H χ → ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ χ.ValuesIn (1 / 2) (algebraMap M ℂ) := by
  first | exact @GlobalTheory.EtaValsNumberField.etaVals | exact GlobalTheory.EtaValsNumberField.etaVals | (intros; apply GlobalTheory.EtaValsNumberField.etaVals <;> assumption)
end _root_.GlobalTheory.T
