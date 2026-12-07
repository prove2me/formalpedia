-- Prove2me | solution 1 for GlobalTheory.InertiaEigenvalues.theoremT_all_records
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:18:31.884392+00:00
-- url     : https://prove2.me/submissions/fe2a4e7f-80bb-4e91-8ffd-507443de0711

import Mathlib
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_06.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingStepTheoremTOfBhattScholzeFontaineStatement
import Definitions.hex_a0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingAdmittedHypothesesAllStatement
import Definitions.hex_4b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BhattScholzeCoefficientsOfPadicIntLatticesStatement
import Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodBoundAllConstantGeForty
import Theorems.hex_9c.hex_27.Thm_GlobalTheory_T_bhattScholze_coefficients_of_padicInt_lattices
import Theorems.hex_53.hex_e9.Thm_GlobalTheory_T_liftingStep_theoremT_of_bhattScholze_fontaine
import Theorems.hex_0e.hex_d9.Thm_GlobalTheory_T_localLifting_admittedHypotheses_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
namespace GlobalTheory.InertiaEigenvalues
theorem _root_.solution :
    GlobalTheory.Published.BhattScholzeIntegral → GlobalTheory.Published.FontaineBcris → GlobalTheory.Published.BlochKatoLocal →
    Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    ∀ C : ℕ, 40 ≤ C → ElementDenominator.Conclusion2 D C := by
  intro hBS hFon hBK hTD hEC D HW F Cm C hC
  exact GlobalTheory.T.liftingStep_theoremT_of_bhattScholze_fontaine (GlobalTheory.T.bhattScholze_coefficients_of_padicInt_lattices hBS) hFon C hC D HW F (GlobalTheory.T.localLifting_admittedHypotheses_all hBK hTD hEC D HW F Cm)
end GlobalTheory.InertiaEigenvalues
