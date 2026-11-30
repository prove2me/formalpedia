-- Prove2me | solution 1 for Formalism.L2.Th1.E.Shift.tele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:02:20.104442+00:00
-- url     : https://prove2.me/submissions/bc445aec-1089-41a8-bbb8-9c290be1ce15

import Definitions.hex_d0.hex_ec.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementS
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_52.hex_ea.Thm_Formalism_L2_Th1_E_Main_unitAt_one
import Theorems.hex_4e.hex_7d.Thm_Formalism_L2_Th1_E_Power_closed
import Theorems.hex_0b.hex_42.Thm_Formalism_L2_Th1_E_Ser_rootInt
import Theorems.hex_99.hex_a5.Thm_Formalism_L2_Th1_E_intRules
import Theorems.hex_79.hex_75.Thm_Formalism_L2_Th1_E_rootInt
import Theorems.hex_36.hex_99.Thm_Formalism_L2_Th1_E_unitAtRules
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.Shift
variable {K : Type} [NormedField K]
namespace Formalism.L2.Th1.E.Shift
theorem _root_.solution [IsUltrametricDist K] (g ψ : ℕ → K⟦X⟧) (c : K) (n : ℕ) (hn : ‖((n + 1 : ℕ) : K)‖ = 1)
    (h0 : OneUnit (g 0)) (hper : g (n + 1) = g 0) (hne : ∀ j, constantCoeff (g j) ≠ 0)
    (hψ : ∀ j, UnitAt 0 (ψ j))
    (hrec : ∀ j, g (j + 2) * g j = (C (c ^ 2) * ψ (j + 1)) * g (j + 1) ^ 2) :
    OneUnit (C (constantCoeff (g 1))⁻¹ * g 1) := by
  obtain ⟨-, -, -, -, -, -, oMul, oPow, oInv, -⟩ := intRules K
  obtain ⟨uMul, uPow, -, -, -⟩ := unitAtRules K
  have key := Power.closed g (fun j => C (c ^ 2) * ψ j) 1 (g 0) n (by simp)
    (fun j _ h => hne j (by rw [h, map_zero])) (fun j _ => hrec j) n le_rfl
  have hprod : ∃ (r : ℕ) (f : K⟦X⟧), UnitAt 0 f ∧
      ∏ j ∈ Finset.range n, (C (c ^ 2) * ψ (j + 1)) ^ (n - j) = C (c ^ r) * f := by
    apply Finset.prod_induction _ (fun f => ∃ (r : ℕ) (f' : K⟦X⟧), UnitAt 0 f' ∧ f = C (c ^ r) * f')
    · rintro _ _ ⟨r1, g1, h1, rfl⟩ ⟨r2, g2, h2, rfl⟩
      exact ⟨r1 + r2, g1 * g2, uMul 0 0 _ _ h1 h2, by rw [pow_add, map_mul]; ring⟩
    · exact ⟨0, 1, Main.unitAt_one, by simp⟩
    · intro j _
      exact ⟨2 * (n - j), _, by simpa using uPow 0 (n - j) _ (hψ (j + 1)),
        by rw [mul_pow, ← map_pow, ← pow_mul]⟩
  obtain ⟨r, _, ⟨a, V, ha, hV, rfl⟩, hpr⟩ := hprod
  rw [hpr, hper, one_pow, one_mul, pow_zero, mul_one, ← pow_succ'] at key
  have hh := hne 1
  have hcc := congrArg constantCoeff key
  rw [map_pow, h0.1, one_pow, map_mul, map_pow, map_mul, map_mul, constantCoeff_C, constantCoeff_C,
    hV.1, mul_one] at hcc
  generalize hh' : constantCoeff (g 1) = h at hh hcc ⊢
  have hV0 : constantCoeff V ≠ 0 := by rw [hV.1]; exact one_ne_zero
  have hVi : V * V⁻¹ = 1 := PowerSeries.mul_inv_cancel V hV0
  have hinv : h⁻¹ ^ (n + 1) = c ^ r * a := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right hcc.symm
  have hY : (C h⁻¹ * g 1) ^ (n + 1) = V⁻¹ * g 0 ^ (n + 1) := by
    calc (C h⁻¹ * g 1) ^ (n + 1) = (V * V⁻¹) * (C (h⁻¹ ^ (n + 1)) * g 1 ^ (n + 1)) := by
          rw [hVi, one_mul, mul_pow, map_pow]
      _ = V⁻¹ * (g 1 ^ (n + 1) * (C (c ^ r) * (C a * V))) := by
          rw [hinv, map_mul]; ring
      _ = _ := by rw [← key]
  have hone : constantCoeff (C h⁻¹ * g 1) = 1 := by
    rw [map_mul, constantCoeff_C, hh', inv_mul_cancel₀ hh]
  refine ⟨hone, rootInt K (n + 1) _ hn hone ?_⟩
  rw [hY]
  exact (oMul _ _ (oInv _ _ hV hVi) (oPow _ _ h0)).2
end Formalism.L2.Th1.E.Shift
