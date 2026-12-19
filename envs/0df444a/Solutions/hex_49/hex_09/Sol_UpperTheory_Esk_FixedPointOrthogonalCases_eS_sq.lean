-- Prove2me | solution 1 for UpperTheory.Esk.FixedPointOrthogonalCases.eS_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T18:08:35.608919+00:00
-- url     : https://prove2.me/submissions/d66c8370-91c9-4109-b309-778140e0e7e5

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_aa.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTailEstimateProof
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FixedPointOrthogonalCases
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.Esk.FixedPointOrthogonalCases
theorem _root_.solution (S : Set (InfinitePlace F)) : eS S * eS S = 1 := Units.ext (diag_sq S)
end UpperTheory.Esk.FixedPointOrthogonalCases
