-- Prove2me | solution 1 for Formalism.L2.Th1.B.KKer.norm_unit_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:25.598986+00:00
-- url     : https://prove2.me/submissions/0bb26402-7911-4172-a679-e81ce9575985

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
import Theorems.hex_f1.hex_5f.Thm_Formalism_L2_Th1_B_KKer_two_dvd_or
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KKer
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
namespace Formalism.L2.Th1.B.KKer
theorem _root_.solution (b : ℤ_[2]) (hb : ‖b‖ = 1) : ‖b ^ 4 - 1‖ ≤ 16⁻¹ := by
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  have key : ∃ e : ℤ_[2], b ^ 4 - 1 = 2 ^ 4 * e := by
    rcases two_dvd_or b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exfalso
      rw [norm_mul, h2] at hb
      have := PadicInt.norm_le_one c
      linarith
    · rcases two_dvd_or c with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨(e + 2 * e ^ 2) * (1 + 4 * (e + 2 * e ^ 2)), by ring⟩
      · exact ⟨(1 + 3 * e + 2 * e ^ 2) * (1 + 4 * (1 + 3 * e + 2 * e ^ 2)), by ring⟩
  obtain ⟨e, he⟩ := key
  rw [he, norm_mul, norm_pow, h2]
  have := PadicInt.norm_le_one e
  have h0 := norm_nonneg e
  norm_num
  linarith
end Formalism.L2.Th1.B.KKer
