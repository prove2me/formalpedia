-- Prove2me | solution 1 for GlobalTheory.Hk.Semisimple.heckeT_semisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:07:49.140008+00:00
-- url     : https://prove2.me/submissions/876f04a8-a8c6-4e54-940b-a4a282f6f05a

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
import Definitions.hex_05.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumDiamondOperatorUnitaryStatement
import Definitions.hex_87.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSelfPosGamma1InterGammaStatement
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSesquilinearHermitianStatement
import Definitions.hex_56.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumHeckeTAdjointStatement
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitSemisimpleCuspForms
import Theorems.hex_58.hex_8c.Thm_GlobalTheory_Hk_Semisimple_heckeT_zero
import Theorems.hex_a7.hex_9e.Thm_GlobalTheory_Hk_Semisimple_ker_sq
import Theorems.hex_a2.hex_d1.Thm_GlobalTheory_T_heckeTOperatorExplicit_cuspForm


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
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.Semisimple
namespace GlobalTheory.Hk.Semisimple
theorem _root_.solution : ∀ (N l q : ℕ) (k : ℤ) (σ : SL(2, ℤ)) (c : ℂ) (n : ℕ), 0 < N → 0 < l → q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, (fun h => GlobalTheory.Hk.heckeT k q σ h - c • h)^[n] ⇑f = 0 → GlobalTheory.Hk.heckeT k q σ ⇑f = c • ⇑f := by
  intro N l q k σ c n hN hl hq hqN hσ
  induction n with
  | zero =>
    intro f hf
    have hf' : ⇑f = 0 := hf
    rw [hf', heckeT_zero, smul_zero]
  | succ n ih =>
    intro f hf
    obtain ⟨sf, hsf⟩ := GlobalTheory.T.heckeTOperatorExplicit_cuspForm N l q k σ hN hq hqN hσ f
    have e : ⇑(sf - c • f) = GlobalTheory.Hk.heckeT k q σ ⇑f - c • ⇑f := by
      rw [CuspForm.coe_sub, CuspForm.coe_smul, hsf]
    rw [Function.iterate_succ_apply] at hf
    have hu := ih (sf - c • f) (by rw [e]; exact hf)
    have h0 := ker_sq hN hl hq hqN hσ c f (sf - c • f) e hu
    rw [h0, CuspForm.coe_zero] at e
    exact sub_eq_zero.mp e.symm
end GlobalTheory.Hk.Semisimple
