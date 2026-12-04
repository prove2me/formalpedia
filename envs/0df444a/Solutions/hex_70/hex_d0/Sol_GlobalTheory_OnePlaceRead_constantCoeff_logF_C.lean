-- Prove2me | solution 1 for GlobalTheory.OnePlaceRead.constantCoeff_logF_C
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:59:09.194706+00:00
-- url     : https://prove2.me/submissions/52601e56-a2d6-40f5-a423-d831309809d2

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_a7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetZ
import Definitions.hex_a3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstCoordZA
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_95.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffPadicLogSeriesUnramifiedEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU GlobalTheory.OnePlace Classical
noncomputable section
open GlobalTheory GlobalTheory.OnePlaceRead
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem solution : PowerSeries.constantCoeff (Formalism.MainNotions.GL3Theta.logF p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [Formalism.MainNotions.GL3Theta.logF]
