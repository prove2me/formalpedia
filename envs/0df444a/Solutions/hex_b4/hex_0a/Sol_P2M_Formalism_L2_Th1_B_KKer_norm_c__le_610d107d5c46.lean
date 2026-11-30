-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_B_KKer_norm_c__le_610d107d5c46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:04:30.574135+00:00
-- url     : https://prove2.me/submissions/6d32ea10-0e9f-4103-905f-a7a0261bba80

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_36.hex_af.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NotInKernelOfMultiplierTorsion
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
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
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
namespace Formalism.L2.Th1.B.KKer
theorem _root_.solution (W : WeierstrassCurve K) (h1 : ‖W.a₁‖ ≤ 1) (h2 : ‖W.a₂‖ ≤ 1) (h3 : ‖W.a₃‖ ≤ 1)
    (h4 : ‖W.a₄‖ ≤ 1) : ‖W.c₄‖ ≤ 1 := by
  have hA : ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun x y hx hy =>
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  have hS : ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun x y hx hy => by
    rw [sub_eq_add_neg]
    exact hA _ _ hx (by rwa [norm_neg])
  have hM : ∀ x y : K, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun x y hx hy => by
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  have hN : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K
  have e : W.c₄ = (W.a₁ * W.a₁ + ((4 : ℕ) : K) * W.a₂) * (W.a₁ * W.a₁ + ((4 : ℕ) : K) * W.a₂) -
      ((24 : ℕ) : K) * (((2 : ℕ) : K) * W.a₄ + W.a₁ * W.a₃) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    push_cast
    ring
  rw [e]
  have hb2 := hA _ _ (hM _ _ h1 h1) (hM _ _ (hN 4) h2)
  exact hS _ _ (hM _ _ hb2 hb2) (hM _ _ (hN 24) (hA _ _ (hM _ _ (hN 2) h4) (hM _ _ h1 h3)))
end Formalism.L2.Th1.B.KKer
