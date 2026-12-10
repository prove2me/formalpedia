-- Prove2me | solution 1 for GlobalTheory.BCT.StabDenom.exists_nat_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T15:18:34.895399+00:00
-- url     : https://prove2.me/submissions/b1d2b7d3-6606-48b4-bc39-32251303ba17

import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_91.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactDefiniteUnitaryRestrictedProduct
import Definitions.hex_fd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorCompactFiniteAdeles
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorDefiniteUnitaryConjugate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a7.hex_81.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_natCast_mem
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_f6.hex_cf.Thm_GlobalTheory_AdeleDenom_exists_nat_mul_integral
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_IntegralMultipleClearDenominators_exists_nat_mul_integral
import Theorems.hex_23.hex_db.Thm_GlobalTheory_IntegralMultipleOfVectors_exists_nat_mul_integral
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c9.hex_67.Thm_GlobalTheory_NatMulIntegralNsmul_exists_nat_mul_integral
import Theorems.hex_fd.hex_bc.Thm_GlobalTheory_NatSmulIntegral_exists_nat_mul_integral
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_13.hex_ea.Thm_GlobalTheory_UnRep_exists_nat_mul_integral
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StabDenom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [IsCMField E]
namespace GlobalTheory.BCT.StabDenom
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → Af E) :
    ∃ d : ℕ, 0 < d ∧ ∀ (k : ι) (w : Pl E),
      (d : w.adicCompletion E) * pLoc E w (a k) ∈ w.adicCompletionIntegers E := by
  choose N hN h using fun k => GlobalTheory.AdeleDenom.exists_nat_mul_integral E (a k)
  refine ⟨∏ k, N k, Finset.prod_pos fun k _ => hN k, fun k w => ?_⟩
  have h' : (N k : w.adicCompletion E) * pLoc E w (a k) ∈ w.adicCompletionIntegers E := by
    have := h k w
    rwa [show ((N k : Af E) * a k) w = pLoc E w ((N k : Af E) * a k) from rfl, map_mul, map_natCast] at this
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem _ _) h'
end GlobalTheory.BCT.StabDenom
