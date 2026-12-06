-- Prove2me | solution 1 for GlobalTheory.TheoremAFinal.integralityFromMetric_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:02.414511+00:00
-- url     : https://prove2.me/submissions/cb25fa2c-9d6a-48ef-9339-ae0f84e57d74

import Mathlib
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_58.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MainFinal
import Definitions.hex_48.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleFunctorExactOnLattices
import Definitions.hex_33.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDdREOfIsCrys
import Definitions.hex_14.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankIotaLetter
import Definitions.hex_dc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingOfEtaleExactDeRhamCrystallineConst
import Theorems.hex_9b.hex_48.Thm_Formalism_MainNotions_N_Ln34_integrality_from_metric_of_large_constant
import Theorems.hex_f8.hex_8a.Thm_GlobalTheory_CrysDdR_finrank_DdRE_of_isCrys
import Theorems.hex_dd.hex_58.Thm_GlobalTheory_LatExact_W_exact
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_NL_IotaLetterRank_finrank_iota_letter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.TheoremAFinal
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), ∀ CA CB CK C : ℝ, 160 ≤ C → ElementDenominator.IntegralityFromMetric D HW F Cm CA CB CK C := by
  intro D HW F Cm CA CB CK C hC
  exact Formalism.MainNotions.N.Ln34.integrality_from_metric_of_large_constant D HW F Cm CA CB CK C hC
    (fun l _ K s LL hG T₀ T₁ T₂ ι π h => GlobalTheory.LatExact.W_exact D HW F l K s LL hG T₀ T₁ T₂ ι π h)
    (GlobalTheory.CrysDdR.finrank_DdRE_of_isCrys D) (GlobalTheory.NL.IotaLetterRank.finrank_iota_letter D HW F Cm)
