-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.FieldDat.imField_le_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:36.324798+00:00
-- url     : https://prove2.me/submissions/61c6f102-4ed4-4391-9c3c-d31d2aeb32cd

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Theorems.hex_f4.hex_53.Thm_GlobalTheory_Mem_Fld_imField_le_kummerField
import Theorems.hex_08.hex_6c.Thm_GlobalTheory_Mem_Fld_FieldDat_V_le_Om

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld
open GlobalTheory.Mem.Fld.FieldDat
variable {P : Pre} (D : FieldDat P)
namespace GlobalTheory.Mem.Fld.FieldDat
theorem _root_.solution : imField P.host.φ₀ ≤ D.Om := (imField_le_kummerField _ _).trans D.V_le_Om
end GlobalTheory.Mem.Fld.FieldDat
