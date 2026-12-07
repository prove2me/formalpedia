-- Prove2me | solution 2 for GlobalTheory.T.normCommuting_twistedConj_compact_mem_twistedCentralizer_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:40:04.891909+00:00
-- url     : https://prove2.me/submissions/0155bbf5-f0e5-4f30-b6d5-65fc8dacde6c

import Mathlib
import Definitions.hex_b7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCommutingTwistedConjCompactMemTwistedCentral
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_e4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCommutingTwistedConjCompactMemTwistedCentralStatement
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_2f.hex_c5.Thm_GlobalTheory_ConjAtPlace_main
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_NormOneProper_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (w : Pl E) (y : GLw n w), (nrmL n w y).val.charpoly.Separable → ∀ C : Set (GLw n w), IsCompact C → ∃ D : Set (GLw n w), IsCompact D ∧ ∀ z : GLw n w, z * nrmL n w y = nrmL n w y * z → z⁻¹ * y * thL n w z ∈ C → ∃ t ∈ twCent (thL n w) y, ∃ d ∈ D, z = t * d := by
  first | exact @GlobalTheory.NormOneProper.main | exact GlobalTheory.NormOneProper.main | (intros; apply GlobalTheory.NormOneProper.main <;> assumption)
end _root_.GlobalTheory.T
