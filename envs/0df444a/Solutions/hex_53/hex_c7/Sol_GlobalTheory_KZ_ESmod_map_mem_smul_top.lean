-- Prove2me | solution 1 for GlobalTheory.KZ.ESmod.map_mem_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T15:52:59.9007+00:00
-- url     : https://prove2.me/submissions/2c3e60eb-9107-4b99-a01e-6a775bea0d92

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTowerStatement
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerModularUnitStatement
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MobToGQScalar
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalMulApply
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_e6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommonLevelSpanMultiple
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiFunctionSubMemOfColumnsCongr
import Definitions.hex_43.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharacterFrobV
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumActUpperRep
import Definitions.hex_15.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClass
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraFrobeniusQuadraticModPrimePow
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_f2.hex_5f.Thm_Formalism_HermitianLattices_Ext_L3_D2_smul_mem_smul
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ESmod
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ESmod
theorem _root_.solution {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (I : Ideal R) (φ : A →ₗ[R] B) {x : A} (hx : x ∈ I • (⊤ : Submodule R A)) :
    φ x ∈ I • (⊤ : Submodule R B) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun y z hy hz => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]; exact Submodule.add_mem _ hy hz
end GlobalTheory.KZ.ESmod
