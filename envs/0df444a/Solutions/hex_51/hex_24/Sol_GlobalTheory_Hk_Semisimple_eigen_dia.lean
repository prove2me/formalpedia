-- Prove2me | solution 1 for GlobalTheory.Hk.Semisimple.eigen_dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:56:09.771125+00:00
-- url     : https://prove2.me/submissions/c7192a83-7ded-4732-860f-a269b9ab9458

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
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_Hk_Semisimple_pet_smul_right
import Theorems.hex_76.hex_48.Thm_GlobalTheory_Hk_Semisimple_pet_lin_right
import Theorems.hex_45.hex_10.Thm_GlobalTheory_Hk_Semisimple_pet_conj
import Theorems.hex_ca.hex_06.Thm_GlobalTheory_Hk_Semisimple_pet_lin_left
import Theorems.hex_3b.hex_bd.Thm_GlobalTheory_Hk_Semisimple_eq_zero_of_pet_self
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_T_peterssonCosetIntegralSum_diamondOperator_unitary
import Theorems.hex_4d.hex_c3.Thm_GlobalTheory_T_peterssonCosetIntegralSum_heckeT_adjoint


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
variable {N l : ℕ} {k : ℤ}
local notation "P" => GlobalTheory.Hk.pet (GlobalTheory.Hk.lev N l) k
namespace GlobalTheory.Hk.Semisimple
theorem _root_.solution (hN : 0 < N) (hl : 0 < l) {q : ℕ} {σ : SL(2, ℤ)} (hq : q.Prime)
    (hqN : ¬ q ∣ N * l) (hσ : GlobalTheory.Hk.IsDia N l q σ) (c : ℂ) (u v : CuspForm (GlobalTheory.Hk.lev N l) k)
    (hv : ⇑v = GlobalTheory.Hk.dia k σ ⇑u) (hu : GlobalTheory.Hk.heckeT k q σ ⇑u = c • ⇑u) :
    c • ⇑u = (starRingEnd ℂ) c • ⇑v := by
  have h1 : P ⇑v ⇑v = P ⇑u ⇑u := by
    rw [hv]; exact GlobalTheory.T.peterssonCosetIntegralSum_diamondOperator_unitary N l k q σ hN hl hσ u u
  have h2 : (starRingEnd ℂ) c * P ⇑u ⇑v = c * P ⇑u ⇑u := by
    have h := GlobalTheory.T.peterssonCosetIntegralSum_heckeT_adjoint N l q k σ σ hN hl hq hqN hσ hσ u u
    rw [hu, ← hv, pet_smul_right hN hl, ← CuspForm.coe_smul, pet_conj hN hl, CuspForm.coe_smul,
      pet_smul_right hN hl, map_mul, ← pet_conj hN hl] at h
    exact h
  have h3 : c * P ⇑v ⇑u = (starRingEnd ℂ) c * P ⇑u ⇑u := by
    have h := congrArg (starRingEnd ℂ) h2
    rw [map_mul, map_mul, ← pet_conj hN hl, ← pet_conj hN hl, Complex.conj_conj] at h
    exact h
  have e : ⇑(c • u - (starRingEnd ℂ) c • v) = c • ⇑u - (starRingEnd ℂ) c • ⇑v := by
    rw [CuspForm.coe_sub, CuspForm.coe_smul, CuspForm.coe_smul]
  have hw : c • u - (starRingEnd ℂ) c • v = 0 := by
    apply eq_zero_of_pet_self hN hl
    have := pet_lin_left hN hl (c • u - (starRingEnd ℂ) c • v) u v c ((starRingEnd ℂ) c)
    rw [← e] at this
    rw [this, e, pet_lin_right hN hl, pet_lin_right hN hl, h1, h2, h3]
    ring
  rw [hw, CuspForm.coe_zero] at e
  exact (sub_eq_zero.mp e.symm)
end GlobalTheory.Hk.Semisimple
