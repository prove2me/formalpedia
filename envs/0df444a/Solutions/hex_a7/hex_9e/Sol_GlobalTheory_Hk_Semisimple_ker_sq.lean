-- Prove2me | solution 1 for GlobalTheory.Hk.Semisimple.ker_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:02:13.612131+00:00
-- url     : https://prove2.me/submissions/32d21135-8436-47e0-9f01-c847365810cf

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
import Theorems.hex_5a.hex_d1.Thm_GlobalTheory_Hk_Semisimple_dia_sub_smul
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_Hk_Semisimple_pet_smul_right
import Theorems.hex_ca.hex_06.Thm_GlobalTheory_Hk_Semisimple_pet_lin_left
import Theorems.hex_3b.hex_bd.Thm_GlobalTheory_Hk_Semisimple_eq_zero_of_pet_self
import Theorems.hex_51.hex_24.Thm_GlobalTheory_Hk_Semisimple_eigen_dia
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c4.hex_28.Thm_GlobalTheory_T_diamondOperatorOfMatrix_cuspForm_gamma1InterGamma0
import Theorems.hex_a2.hex_d1.Thm_GlobalTheory_T_heckeTOperatorExplicit_cuspForm
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_T_hecke_operator_commutes_diamond
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_T_peterssonCosetIntegralSum_diamondOperator_unitary
import Theorems.hex_4d.hex_c3.Thm_GlobalTheory_T_peterssonCosetIntegralSum_heckeT_adjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.Semisimple
variable {N l : ℕ} {k : ℤ}
local notation "P" => GlobalTheory.Hk.pet (GlobalTheory.Hk.lev N l) k
namespace GlobalTheory.Hk.Semisimple
theorem _root_.solution (hN : 0 < N) (hl : 0 < l) {q : ℕ} {σ : SL(2, ℤ)} (hq : q.Prime)
    (hqN : ¬ q ∣ N * l) (hσ : GlobalTheory.Hk.IsDia N l q σ) (c : ℂ) (g u : CuspForm (GlobalTheory.Hk.lev N l) k)
    (hg : ⇑u = GlobalTheory.Hk.heckeT k q σ ⇑g - c • ⇑g) (hu : GlobalTheory.Hk.heckeT k q σ ⇑u = c • ⇑u) :
    u = 0 := by
  obtain ⟨v, hv⟩ := GlobalTheory.T.diamondOperatorOfMatrix_cuspForm_gamma1InterGamma0 N l k q σ hN hσ u
  obtain ⟨dg, hdg⟩ := GlobalTheory.T.diamondOperatorOfMatrix_cuspForm_gamma1InterGamma0 N l k q σ hN hσ g
  obtain ⟨sdg, hsdg⟩ := GlobalTheory.T.heckeTOperatorExplicit_cuspForm N l q k σ hN hq hqN hσ dg
  have hw := eigen_dia hN hl hq hqN hσ c u v hv hu
  have hcomm : GlobalTheory.Hk.heckeT k q σ (GlobalTheory.Hk.dia k σ ⇑g)
      = GlobalTheory.Hk.dia k σ (GlobalTheory.Hk.heckeT k q σ ⇑g) :=
    GlobalTheory.T.hecke_operator_commutes_diamond N l q k q σ σ hN hq hqN hσ hσ (CuspForm.toModularFormₗ g)
  have hv' : ⇑v = (1 : ℂ) • ⇑sdg - c • ⇑dg := by
    rw [hv, hg, dia_sub_smul, ← hcomm, hsdg, hdg, one_smul]
  have h1 : P ⇑v ⇑v = P ⇑u ⇑u := by
    rw [hv]; exact GlobalTheory.T.peterssonCosetIntegralSum_diamondOperator_unitary N l k q σ hN hl hσ u u
  have h2 : P ⇑sdg ⇑v = (starRingEnd ℂ) c * P ⇑dg ⇑v := by
    have h := GlobalTheory.T.peterssonCosetIntegralSum_heckeT_adjoint N l q k σ σ hN hl hq hqN hσ hσ dg u
    rw [← hsdg, ← hv, hu, hw, pet_smul_right hN hl] at h
    exact h
  apply eq_zero_of_pet_self hN hl
  have h3 := pet_lin_left hN hl v sdg dg 1 c
  rw [← hv', h1, h2] at h3
  rw [h3]
  simp
end GlobalTheory.Hk.Semisimple
