-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.full_of_normPow_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:32.688254+00:00
-- url     : https://prove2.me/submissions/407bb949-16e5-4652-a45a-25cd05bcda1d

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_28.hex_ea.Thm_GlobalTheory_ThLoc_GoodTwo_full_of_open
import Theorems.hex_8e.hex_80.Thm_GlobalTheory_ThLoc_GoodTwo_twoIsogeny_discriminant_ratio_cubic
import Theorems.hex_73.hex_d1.Thm_GlobalTheory_ThLoc_GoodTwo_exists_unit_conjugate_norm_two_power_two_adic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (hN : NormPow) (hC : Chain) : Full :=
  full_of_open twoIsogeny_discriminant_ratio_cubic hN hC exists_unit_conjugate_norm_two_power_two_adic
end GlobalTheory.ThLoc.GoodTwo
