-- Prove2me | solution 1 for GlobalTheory.FlagMeas.CompactAlg.exists_algebra_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:41:16.575949+00:00
-- url     : https://prove2.me/submissions/6ff92e11-610f-4a3d-bdd3-c7a945d331fc

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
import Theorems.hex_99.hex_2e.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_orthonormal
import Theorems.hex_be.hex_cb.Thm_GlobalTheory_FlagMeas_CompactAlg_finrank_skewPart
import Theorems.hex_52.hex_05.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_flag_algebra
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}
namespace GlobalTheory.FlagMeas.CompactAlg
theorem _root_.solution (ε : Fin n → Bool) {a : ℕ} (j : Fin a → ℕ)
    (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) (hW : IsIsoFlag ε j W) (p q : ℕ)
    (hp : (univ.filter fun a => ε a = true).card = p) (hq : (univ.filter fun a => ε a = false).card = q) :
    ∃ (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
      (E : Fin ((p - ∑ i, j i) ^ 2 + (q - ∑ i, j i) ^ 2 + ∑ i, j i ^ 2) → Matrix (Fin n) (Fin n) ℂ),
      (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) ∧ (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) ∧
      (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) ∧
      maxK ε ∩ flagM ε W = {g | uMat g - 1 ∈ A} := by
  obtain ⟨B, hB, hd⟩ := exists_flag_algebra ε j W hW p q hp hq
  have hJ := Formalism.REAL.Jm_mul_self ε
  have hJs := Formalism.REAL.Jm_conjTranspose ε
  have hstar : ∀ X ∈ B, Xᴴ ∈ B := by
    intro X hX
    rw [hB] at hX ⊢
    refine ⟨?_, fun i y hy => ⟨(hX.2 i y hy).2, by simpa using (hX.2 i y hy).1⟩⟩
    have := congrArg conjTranspose hX.1
    rw [conjTranspose_mul, conjTranspose_mul, hJs] at this
    exact this.symm
  obtain ⟨E, hE, hsp⟩ := exists_orthonormal (skewPart B) _ ((finrank_skewPart B hstar).trans hd)
  refine ⟨B.restrictScalars ℝ, E, ?_, hE, ?_, ?_⟩
  · intro X hX Y hY
    rw [Submodule.restrictScalars_mem, hB] at hX hY ⊢
    refine ⟨by rw [← mul_assoc, hX.1, mul_assoc, hY.1, mul_assoc], fun i y hy => ⟨?_, ?_⟩⟩
    · rw [← mulVec_mulVec]; exact (hX.2 i _ (hY.2 i y hy).1).1
    · rw [conjTranspose_mul, ← mulVec_mulVec]; exact (hY.2 i _ (hX.2 i y hy).2).2
  · intro X
    rw [hsp]
    refine and_congr_right fun hX => ?_
    have h1 := ((hB X).1 hX).1
    rw [Formalism.REAL.inG, h1, ← add_mul]
    constructor
    · intro h
      have := congrArg (· * Formalism.REAL.Jm ε) h
      simp only [mul_assoc, hJ, mul_one, zero_mul] at this
      exact eq_neg_of_add_eq_zero_left this
    · intro h; rw [h]; simp
  · ext g
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ B := by
      rw [hB]; exact ⟨by simp, fun i y hy => by simpa using hy⟩
    have h2 : uMat g - 1 ∈ B ↔ uMat g ∈ B :=
      ⟨fun h => by simpa using B.add_mem h h1, fun h => B.sub_mem h h1⟩
    have hg : (uMat g)ᴴ * Formalism.REAL.Jm ε * uMat g = Formalism.REAL.Jm ε := g.2
    change _ ↔ uMat g - 1 ∈ B
    rw [h2, hB]
    refine and_congr_left fun _ => ?_
    change (uMat g)ᴴ * uMat g = 1 ↔ _
    constructor
    · intro h
      have h' := mul_eq_one_comm.1 h
      conv_rhs => rw [← hg, ← mul_assoc, ← mul_assoc, h', one_mul]
    · intro h
      rw [mul_assoc, h, ← mul_assoc] at hg
      have := congrArg (· * Formalism.REAL.Jm ε) hg
      simpa only [mul_assoc, hJ, mul_one] using this
end GlobalTheory.FlagMeas.CompactAlg
