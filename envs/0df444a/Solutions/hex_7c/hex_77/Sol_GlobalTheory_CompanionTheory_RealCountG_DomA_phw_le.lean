-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.DomA.phw_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:01:36.576082+00:00
-- url     : https://prove2.me/submissions/a4c26877-b1b3-4e56-b9e3-ec8c7744e9f2

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff
import Theorems.hex_65.hex_0f.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_exists_top_add
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_Bd_mul
import Theorems.hex_d2.hex_38.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_Bd_add
import Theorems.hex_e5.hex_fa.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_bd_altL
import Theorems.hex_2b.hex_f0.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_bd_pPL
import Theorems.hex_f6.hex_10.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_delZ_antitone
import Theorems.hex_fe.hex_9f.Thm_GlobalTheory_CompanionTheory_RealCountG_DomA_coeff_altL_delZ
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.DomA
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.DomA
theorem _root_.solution (w : Fin n → ℤ) (hw : Antitone w) (lam : Fin n → ℤ) (hlam : Antitone lam) (p : LP n)
    (h : p * altL (delZ n) ^ 2 = pPL n * altL (lam + delZ n) ^ 2) (μ : Fin n → ℤ) (hμ : p.coeff μ ≠ 0) :
    phw w μ ≤ (∑ a, ∑ b, max 0 (w a - w b)) + 2 * phw w lam := by
  set φ := phw w
  have hA1 : (altL (delZ n)).coeff (delZ n) ≠ 0 := by rw [coeff_altL_delZ]; exact one_ne_zero
  have hA1ne : altL (delZ n) ≠ 0 := by
    intro h0; rw [h0] at hA1; exact hA1 rfl
  have hp : p ≠ 0 := by
    intro h0; rw [h0] at hμ; exact hμ rfl
  obtain ⟨a, b, _, _, hab, hamax, hbmax⟩ := exists_top_add φ p (altL (delZ n)) hp hA1ne
  have hpA : p * altL (delZ n) ≠ 0 := by
    intro h0; rw [h0] at hab; exact hab rfl
  obtain ⟨c, d, _, _, hcd, hcmax, hdmax⟩ := exists_top_add φ _ _ hpA hA1ne
  have hR : (pPL n * altL (lam + delZ n) ^ 2).coeff (c + d) ≠ 0 := by
    rw [← h, sq, ← mul_assoc]; exact hcd
  have hB : Bd φ (pPL n * altL (lam + delZ n) ^ 2)
      ((∑ a, ∑ b, max 0 (w a - w b)) + (φ (lam + delZ n) + φ (lam + delZ n))) := by
    rw [sq]
    exact (bd_pPL w).mul ((bd_altL w _ hw (hlam.add delZ_antitone)).mul
      (bd_altL w _ hw (hlam.add delZ_antitone)))
  have e1 := hB _ hR
  have e2 := hamax μ hμ
  have e3 := hcmax _ hab
  have e4 := hbmax _ hA1
  have e5 := hdmax _ hA1
  rw [map_add] at e1 e3
  rw [map_add] at e1
  linarith
end GlobalTheory.CompanionTheory.RealCountG.DomA
