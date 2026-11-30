-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.pTop_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:28:25.341209+00:00
-- url     : https://prove2.me/submissions/ec964d03-03c5-4997-a7a0-6dd7ceb5e3bd

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_71.hex_1f.Thm_GlobalTheory_Amp_StabHaar_exists_mp
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_Amp_StabHaar_nilp_of_strict
import Theorems.hex_c4.hex_64.Thm_GlobalTheory_Amp_StabHaar_strIn_zero
import Theorems.hex_21.hex_62.Thm_GlobalTheory_Amp_StabHaar_upperIn_eq
import Theorems.hex_fe.hex_da.Thm_GlobalTheory_Amp_StabHaar_strIn_nilp
import Theorems.hex_2b.hex_e9.Thm_GlobalTheory_Amp_StabHaar_uEmb_pEl
import Theorems.hex_2e.hex_25.Thm_GlobalTheory_Amp_StabHaar_pTop_eq
import Theorems.hex_a8.hex_94.Thm_GlobalTheory_Amp_StabHaar_topL_inj
import Theorems.hex_ae.hex_38.Thm_GlobalTheory_Amp_StabHaar_topC_topL
import Theorems.hex_2d.hex_4e.Thm_GlobalTheory_Amp_StabHaar_TopC_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_be.hex_ca.Thm_GlobalTheory_Amp_NCoord_det_upper
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {β : Fin r → ℕ} (hβ : ∀ a b : Fin r, j ≤ b.val → (β a = β b ↔ j ≤ a.val)) (x : UTin β → ℂ) :
    ∃ T : PTop k r j → PTop k r j, MeasurePreserving T volume volume ∧
      ∀ q, uEmb k r (upperIn β x) * pTop k r j q = pTop k r j (T q) * uEmb k r (upperIn β x) := by
  set A := strIn β x with hA
  have hAn : IsNilpotent A := strIn_nilp β x
  have hA0 : ∀ a c : Fin r, a.val < j → j ≤ c.val → A a c = 0 := fun a c ha hc =>
    strIn_zero β x fun h => by have := (hβ a c hc).1 h.2; omega
  let N₁ : Module.End ℝ (Matrix (Fin r) (Fin (k + 1)) ℂ) :=
    { toFun := fun B => Aᴴᵀ * B, map_add' := fun _ _ => Matrix.mul_add _ _ _, map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let L : Module.End ℝ (Matrix (Fin r) (Fin r) ℂ) := LinearMap.mulLeft ℝ A
  let R : Module.End ℝ (Matrix (Fin r) (Fin r) ℂ) := LinearMap.mulRight ℝ Aᴴ
  have hL : IsNilpotent L := (LinearMap.isNilpotent_mulLeft_iff _ _).2 hAn
  have hR : IsNilpotent R := (LinearMap.isNilpotent_mulRight_iff _ _).2 (by
    obtain ⟨n, hn⟩ := hAn
    exact ⟨n, by rw [← Matrix.conjTranspose_pow, hn, Matrix.conjTranspose_zero]⟩)
  have hc : Commute L R := LinearMap.commute_mulLeft_right _ _
  have h2 : IsNilpotent (L + R + L * R) :=
    Commute.isNilpotent_add (((Commute.refl L).mul_right hc).add_left (hc.symm.mul_right (Commute.refl R)))
      (hc.isNilpotent_add hL hR) (hc.isNilpotent_mul_right hL)
  have h1 : IsNilpotent N₁ := by
    obtain ⟨n, hn⟩ := nilp_of_strict Aᴴᵀ fun a b h => by
      rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, hA, strIn_zero β x fun h' => h h'.1, star_zero]
    have : ∀ (m : ℕ) B, (N₁ ^ m) B = Aᴴᵀ ^ m * B := fun m => by
      induction m with
      | zero => simp
      | succ m ih => intro B; rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Matrix.mul_assoc]; rfl
    exact ⟨n, LinearMap.ext fun B => by rw [this, hn]; simp⟩
  let N : Module.End ℝ (Amb k r) := LinearMap.prodMap N₁ (L + R + L * R)
  have hN : ∀ y : Amb k r, y + N y = ((1 + A)ᴴᵀ * y.1, (1 + A) * y.2 * (1 + A)ᴴ) := fun y => by
    refine Prod.ext ?_ ?_
    · show y.1 + Aᴴᵀ * y.1 = _
      simp [Matrix.add_mul]
    · show y.2 + (A * y.2 + y.2 * Aᴴ + A * (y.2 * Aᴴ)) = (1 + A) * y.2 * (1 + A)ᴴ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]; noncomm_ring
  have hNn : IsNilpotent N := by
    obtain ⟨n, hn⟩ := h1
    obtain ⟨m, hm⟩ := h2
    have : ∀ p : ℕ, N ^ p = LinearMap.prodMap (N₁ ^ p) ((L + R + L * R) ^ p) := fun p => by
      induction p with
      | zero => exact LinearMap.prodMap_id.symm
      | succ p ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl
    exact ⟨n + m, by rw [this, pow_add, pow_add, hn, hm, zero_mul, mul_zero]; exact LinearMap.prodMap_zero⟩
  obtain ⟨T, hT, h⟩ := exists_mp volume (topL k r j) topL_inj N hNn (fun q => TopC.mem (by
    have hq := topC_topL q
    have hS : ∀ a b : Fin r, a.val < j → (A * (topL k r j q).2) a b = 0 := fun a b ha => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c.val < j
      · rw [hq.2.2 c b hc, mul_zero]
      · rw [hA0 a c ha (by omega), zero_mul]
    refine ⟨fun a ha => funext fun i => ?_, ?_, fun a b ha => ?_⟩
    · show (Aᴴᵀ * (topL k r j q).1) a i = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c.val < j
      · rw [hq.1 c hc]; simp
      · rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, hA0 a c ha (by omega), star_zero, zero_mul]
    · show (A * (topL k r j q).2 + (topL k r j q).2 * Aᴴ + A * ((topL k r j q).2 * Aᴴ))ᴴ =
        -(A * (topL k r j q).2 + (topL k r j q).2 * Aᴴ + A * ((topL k r j q).2 * Aᴴ))
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hq.2.1]
      noncomm_ring
    · show (A * (topL k r j q).2 + (topL k r j q).2 * Aᴴ + A * ((topL k r j q).2 * Aᴴ)) a b = 0
      rw [← Matrix.mul_assoc, Matrix.add_apply, Matrix.add_apply, hS a b ha, Matrix.mul_apply, Matrix.mul_apply]
      simp [hS a _ ha, hq.2.2 a _ ha])) 0
  refine ⟨T, hT, fun q => ?_⟩
  have hd : IsUnit (upperIn β x).det := by rw [upperIn, UEmb.det_upper]; exact isUnit_one
  rw [pTop_eq, pTop_eq, h, map_zero, zero_add, hN, uEmb_pEl _ hd, upperIn_eq]
end GlobalTheory.Amp.StabHaar
