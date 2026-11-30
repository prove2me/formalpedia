-- Prove2me | solution 1 for Formalism.L2.Th1.B.KKer.norm_coe_unit_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:16.055685+00:00
-- url     : https://prove2.me/submissions/bc1052ee-1b58-4cf6-9fc7-ffbad353c5a8

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
import Theorems.hex_8b.hex_c6.Thm_Formalism_L2_Th1_B_KKer_norm_unit_pow_four
import Theorems.hex_68.hex_76.Thm_Formalism_L2_Th1_B_KKer_coe_eq_algebraMap
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_11.hex_4a.Thm_Formalism_InvariantFactorPaths_G7_WModel_norm_def
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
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
theorem _root_.solution (b : ℤ_[2]) (hb : ‖b‖ = 1) :
    ‖((b : ℚ_[2]) : ℂ_[2]) ^ 4 - 1‖ ≤ 16⁻¹ := by
  have e : ((b : ℚ_[2]) : ℂ_[2]) ^ 4 - 1 = (((b ^ 4 - 1 : ℤ_[2]) : ℚ_[2]) : ℂ_[2]) := by
    rw [coe_eq_algebraMap, coe_eq_algebraMap]
    push_cast
    simp
  rw [e, PadicComplex.norm_extends', PadicInt.norm_def.symm]
  exact norm_unit_pow_four b hb
end Formalism.L2.Th1.B.KKer
