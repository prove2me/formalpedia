-- Prove2me | solution 1 for GlobalTheory.Hk.coef_heckeT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:32.069819+00:00
-- url     : https://prove2.me/submissions/f7cf3068-a868-4a80-b610-1d2885f0a93d

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffPeriodOneEqOfHasSumStatement
import Definitions.hex_75.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGamStatement
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1InterGamma0ModularFormHasSumQExpansionStatement
import Definitions.hex_0e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeUOperatorExplicitStatement
import Definitions.hex_34.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeVOperatorExplicitStatement
import Definitions.hex_cb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffHeckeTOperatorGamma1InterGamma0
import Theorems.hex_51.hex_84.Thm_GlobalTheory_T_diamondOperatorOfMatrix_modularForm_gamma1InterGamma0
import Theorems.hex_67.hex_2b.Thm_GlobalTheory_T_gamma1InterGamma0_modularForm_hasSum_qExpansion
import Theorems.hex_e6.hex_90.Thm_GlobalTheory_T_hasSum_heckeUOperatorExplicit
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_T_hasSum_heckeVOperatorExplicit
import Theorems.hex_04.hex_a0.Thm_GlobalTheory_T_qExpansionCoeffPeriodOne_eq_of_hasSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution : ∀ (N l q : ℕ) (k : ℤ) (σ : SL(2, ℤ)), 0 < N → q.Prime → ¬ q ∣ N * l →
    GlobalTheory.Hk.IsDia N l q σ → ∀ (f : ModularForm (GlobalTheory.Hk.lev N l) k) (n : ℕ),
    GlobalTheory.Hk.coef (GlobalTheory.Hk.heckeT k q σ ⇑f) n = GlobalTheory.Hk.coef ⇑f (q * n) +
      (q : ℂ) ^ (k - 1) * (if q ∣ n then GlobalTheory.Hk.coef (GlobalTheory.Hk.dia k σ ⇑f) (n / q) else 0) := by
  intro N l q k σ hN hq _ hσ f n
  have hq0 : 0 < q := hq.pos
  obtain ⟨g, hg⟩ := GlobalTheory.T.diamondOperatorOfMatrix_modularForm_gamma1InterGamma0 N l k (q : ℤ) σ hN hσ f
  have hf := GlobalTheory.T.gamma1InterGamma0_modularForm_hasSum_qExpansion N l k hN f
  have hgs := GlobalTheory.T.gamma1InterGamma0_modularForm_hasSum_qExpansion N l k hN g
  have hU := GlobalTheory.T.hasSum_heckeUOperatorExplicit q (⇑f) (fun m => GlobalTheory.Hk.coef ⇑f m) hq0 hf
  have hV := GlobalTheory.T.hasSum_heckeVOperatorExplicit q (⇑g) (fun m => GlobalTheory.Hk.coef ⇑g m) hq0 hgs
  have hsum : ∀ τ : ℍ, HasSum (fun m => (GlobalTheory.Hk.coef ⇑f (q * m) +
      (q : ℂ) ^ (k - 1) * (if q ∣ m then GlobalTheory.Hk.coef ⇑g (m / q) else 0)) •
        Function.Periodic.qParam 1 τ ^ m) (GlobalTheory.Hk.heckeT k q σ ⇑f τ) := by
    intro τ
    have h2 := (hU τ).add ((hV τ).mul_left ((q : ℂ) ^ (k - 1)))
    have e : GlobalTheory.Hk.heckeT k q σ ⇑f τ =
        GlobalTheory.Hk.uOp q ⇑f τ + (q : ℂ) ^ (k - 1) * GlobalTheory.Hk.vOp q ⇑g τ := by
      rw [hg]; rfl
    rw [e]
    convert h2 using 1
    funext m
    simp only [smul_eq_mul]
    ring
  rw [GlobalTheory.T.qExpansionCoeffPeriodOne_eq_of_hasSum _ _ hsum n, ← hg]
end GlobalTheory.Hk
