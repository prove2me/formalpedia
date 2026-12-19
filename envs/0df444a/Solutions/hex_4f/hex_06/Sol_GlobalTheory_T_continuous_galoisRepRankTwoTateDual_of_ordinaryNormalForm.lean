-- Prove2me | solution 1 for GlobalTheory.T.continuous_galoisRepRankTwoTateDual_of_ordinaryNormalForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:01:55.66384+00:00
-- url     : https://prove2.me/submissions/1dff1730-ead5-4764-b81e-d979b55cda53

import Mathlib
import Definitions.hex_e6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_36.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousGaloisRepRankTwoTateDualOfOrdinaryNormStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f1.hex_fa.Thm_GlobalTheory_Ord2_DualCont_continuous_galoisRepRankTwoTateDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → Continuous (dual1 W) := by
  first | exact @GlobalTheory.Ord2.DualCont.continuous_galoisRepRankTwoTateDual | exact GlobalTheory.Ord2.DualCont.continuous_galoisRepRankTwoTateDual | (intros; apply GlobalTheory.Ord2.DualCont.continuous_galoisRepRankTwoTateDual <;> assumption)
end _root_.GlobalTheory.T
