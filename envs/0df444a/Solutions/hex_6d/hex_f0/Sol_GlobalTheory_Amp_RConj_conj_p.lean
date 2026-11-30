-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.conj_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:48:02.176262+00:00
-- url     : https://prove2.me/submissions/c59b49ce-3655-4f22-84f9-031d418f973e

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_f0.hex_aa.Thm_GlobalTheory_Amp_RConj_herm_mulVec
import Theorems.hex_d5.hex_68.Thm_GlobalTheory_Amp_RConj_herm_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8f.hex_22.Thm_GlobalTheory_Amp_Rad_Hb_apply
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_Amp_Rad_sum3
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


section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
section
variable (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
end
private lemma sum_star_mulVec_mul_sg_mul_eq {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M ∈ UH (Hb k))
    (v : Fin (k + 1) → ℂ) (n : Fin (k + 1)) :
    ∑ m, star ((M *ᵥ v) m) * sg k m * M m n = star (v n) * sg k n := by
  have hU : ∀ l, ∑ m, star (M m l) * sg k m * M m n = if l = n then sg k l else 0 := by
    intro l
    have h := congrFun (congrFun hM l) n
    rw [← Hb_apply, ← h]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Hb_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc ∑ m, star ((M *ᵥ v) m) * sg k m * M m n
      = ∑ m, ∑ l, star (v l) * (star (M m l) * sg k m * M m n) := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        ring
    _ = ∑ l, star (v l) * ∑ m, star (M m l) * sg k m * M m n := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = star (v n) * sg k n := by
        simp only [hU, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end GlobalTheory.Amp.RConj
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution {j : ℕ} {g : Mat k r} {c : ℂ} {Y Z : Matrix (Fin r) (Fin r) ℂ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hg : HasBlocks g (c • Fj r j) Y Z M) (hc : ‖c‖ = 1) (hM : M ∈ UH (Hb k))
    (hZ : ∀ a b : Fin r, j ≤ a.val ∨ j ≤ b.val → Z a b = 0)
    (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (hB : ∀ a : Fin r, a.val < j → B a = 0)
    (hS : ∀ a b : Fin r, a.val < j ∨ b.val < j → S a b = 0) :
    g * pEl k r B S = pEl k r (fun a => star c • M *ᵥ B a) S * g := by
  obtain ⟨hee, hew, hes, hwe, hww, hws, hse, hsw, hss⟩ := hg
  have hD : ∀ a b : Fin r, (c • Fj r j) a b = if a = b then (if j ≤ a.val then c else 0) else 0 := by
    intro a b
    simp only [Fj, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hcc : star c * c = 1 := by
    have h2 : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, h2]; simp
  have hB' : ∀ a : Fin r, a.val < j → star c • M *ᵥ B a = 0 := by
    intro a h
    rw [hB a h, mulVec_zero, smul_zero]
  have hv1 : ∀ a b : Fin r,
      ∑ x, (S a x - herm (Hb k) (star c • M *ᵥ B x) (star c • M *ᵥ B a) / 2) * Z x b = 0 := by
    intro a b
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : j ≤ x.val
    · rw [hZ x b (Or.inl h), mul_zero]
    · push_neg at h
      rw [hS a x (Or.inr h), hB' x h]
      simp [herm]
  ext x y
  induction x using cases3 <;> induction y using cases3 <;>
    simp only [Matrix.mul_apply, sum3, hee, hew, hes, hwe, hww, hws, hse, hsw, hss, hD, pEl_ee, pEl_ew, pEl_es,
      pEl_we, pEl_ww, pEl_ws, pEl_se, pEl_sw, pEl_ss, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, mul_ite, ite_mul, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  all_goals first
    | rfl
    | (rw [hv1, add_zero]; split_ifs <;> simp_all)
    | (rename_i a n
       by_cases h : j ≤ a.val
       · rw [if_pos h, ← sum_star_mulVec_mul_sg_mul_eq hM (B a) n, ← Finset.sum_neg_distrib, Finset.mul_sum]
         apply Finset.sum_congr rfl
         intro x _
         simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_star]
         ring
       · rw [if_neg h, hB' a (by omega)]
         simp)
    | (rename_i a b
       rw [add_comm]
       congr 1
       by_cases ha : j ≤ a.val <;> by_cases hb : j ≤ b.val
       · simp only [ha, hb, if_true, herm_smul, herm_mulVec hM, star_star, hcc, one_mul]
         ring
       · simp only [ha, hb, if_true, if_false, hS a b (Or.inr (by omega)), hB b (by omega)]
         simp [herm]
       · simp only [ha, hb, if_true, if_false, hS a b (Or.inl (by omega)), hB' a (by omega)]
         simp [herm]
       · simp only [ha, hb, if_false])
    | (rename_i m a
       rw [ite_self, zero_add]
       symm
       apply Finset.sum_eq_zero
       intro x _
       by_cases h : j ≤ x.val
       · rw [hZ x a (Or.inl h), mul_zero]
       · rw [hB' x (by omega)]
         simp)
    | (rename_i m b
       by_cases h : j ≤ b.val
       · rw [if_pos h]
         simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
         linear_combination -(∑ x, M m x * B b x) * hcc
       · rw [if_neg h, hB b (by omega)]
         simp)
    | (rw [ite_self, zero_add])
    | (rename_i a n
       apply Finset.sum_eq_zero
       intro x _
       by_cases h : j ≤ x.val
       · rw [hZ a x (Or.inr h), zero_mul]
       · rw [hB x (by omega)]
         simp)
    | (rename_i a b
       have hz : ∑ x, Z a x * (S x b - herm (Hb k) (B b) (B x) / 2) = 0 := by
         apply Finset.sum_eq_zero
         intro x _
         by_cases h : j ≤ x.val
         · rw [hZ a x (Or.inr h), zero_mul]
         · rw [hS x b (Or.inl (by omega)), hB x (by omega)]
           simp [herm]
       simp only [hz, zero_add, add_zero]
       split_ifs <;> simp_all)
    | (clear hee hew hes hwe hww hws hse hsw hss hD hZ hS hB hc hM hv1; done)
end GlobalTheory.Amp.RConj
