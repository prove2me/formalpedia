-- Prove2me | solution 1 for Formalism.L2.Th1.B.LCm.theta_zero_two_adic_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:15:48.721538+00:00
-- url     : https://prove2.me/submissions/d804f05f-e7d7-4dbb-9519-6c4c74d1f543

import Definitions.hex_b8.hex_9c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_TwoTorsionKernelUniqueHolds
import Definitions.hex_d4.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_CoeffTwoPSeries
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Definitions.hex_4c.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementL
import Definitions.hex_42.hex_b7.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ThetaZeroTwoComplexMult
import Theorems.hex_5c.hex_1c.Thm_Formalism_L2_Th1_B_LCm_roots_two_adic_holds
import Theorems.hex_9d.hex_0b.Thm_Formalism_L2_Th1_B_LCm_mulStable_conj
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_fb.hex_8e.Thm_Formalism_L2_Th1_B_KFin_PointsTwoFinal_of
import Theorems.hex_1e.hex_78.Thm_Formalism_L2_Th1_B_KFin_Th0TwoFinal_of
import Theorems.hex_e0.hex_e1.Thm_Formalism_L2_Th1_B_KFin_kernel_stable_of_integral_kernel
import Theorems.hex_a5.hex_cd.Thm_Formalism_L2_Th1_B_KKer_KernelIntegral_of
import Theorems.hex_b4.hex_16.Thm_Formalism_L2_Th1_B_KNorm_kappa_norm_holds
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_Th1_B_KNorm_torsion_norm_bound_holds
import Theorems.hex_04.hex_a8.Thm_Formalism_L2_Th1_B_KNorm_two_torsion_kernel_unique_holds
import Theorems.hex_78.hex_44.Thm_Formalism_L2_Th1_B_KSum_kappa_sum_holds
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.LCm
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.L2.Th1.F (MulStable)
open Formalism.L2.Th1.E (Unif ptW inW px IntCurve OneUnit GaussOne)
open Polynomial
namespace Formalism.L2.Th1.B.LCm
theorem _root_.solution : ThetaZeroTwoTrace := by
  have KI : KernelIntegral := KKer.KernelIntegral_of KNorm.two_torsion_kernel_unique_holds
    KNorm.torsion_norm_bound_holds KNorm.kappa_norm_holds KSum.kappa_sum_holds
  have hF : ThetaZeroAtTwo :=
    KFin.Th0TwoFinal_of (KFin.PointsTwoFinal_of KI (KFin.kernel_stable_of_integral_kernel KI) KNorm.two_torsion_kernel_unique_holds)
  intro L ι W hU hI ha α ω₀ T N hα hT hN hTo hNe hω h1 h2
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h0 : (T : ℂ) = 0 := by rw [← hT]; simp
    have hT0 : T = 0 := by exact_mod_cast h0
    obtain ⟨k, hk⟩ := hTo
    omega
  obtain ⟨b, b', hb, hb', (⟨e1, e2⟩ | ⟨e1, e2⟩)⟩ := roots_two_adic_holds ι α T N hT hN hTo hNe
  · exact hF L ι W hU hI ha α ω₀ b b' hα0 hα e1 e2 hb hb' hω h2
  · have hc : conj (conj α) = α := Complex.conj_conj α
    have hs := mulStable_conj L α T hα hT
    exact hF L ι W hU hI ha (conj α) ω₀ b b' (by simpa using hα0) hs e2
      (by rw [hc]; exact e1) hb hb' hω (by rw [hc]; exact h1)
end Formalism.L2.Th1.B.LCm
