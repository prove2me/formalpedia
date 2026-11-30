-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.exists_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:32:28.123329+00:00
-- url     : https://prove2.me/submissions/b6ee5a69-6938-45c4-9799-dfde9a41431b

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_b3.hex_19.Thm_GlobalTheory_Amp_RConj_exists_perm
import Theorems.hex_69.hex_99.Thm_GlobalTheory_Amp_RConj_apply_of_mem_XstJ
import Theorems.hex_63.hex_70.Thm_GlobalTheory_Amp_RConj_mulVec_bvec
import Theorems.hex_53.hex_7d.Thm_GlobalTheory_Amp_RConj_H_sq
import Theorems.hex_cb.hex_c4.Thm_GlobalTheory_Amp_RConj_isUnit_det_of_mem
import Theorems.hex_02.hex_d6.Thm_GlobalTheory_Amp_RConj_pairing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_Amp_Rad_H_ee
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_Amp_Rad_H_es
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_Amp_Rad_H_ew
import Theorems.hex_f8.hex_9e.Thm_GlobalTheory_Amp_Rad_H_se
import Theorems.hex_02.hex_79.Thm_GlobalTheory_Amp_Rad_H_ss
import Theorems.hex_2b.hex_23.Thm_GlobalTheory_Amp_Rad_H_sw
import Theorems.hex_47.hex_00.Thm_GlobalTheory_Amp_Rad_H_we
import Theorems.hex_49.hex_29.Thm_GlobalTheory_Amp_Rad_H_ws
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_Amp_Rad_H_ww
import Theorems.hex_8f.hex_22.Thm_GlobalTheory_Amp_Rad_Hb_apply
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_Amp_Rad_eI_ne_esI
import Theorems.hex_c4.hex_78.Thm_GlobalTheory_Amp_Rad_esI_inj
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Amp_Rad_esI_ne_eI
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_Amp_Rad_mulVec_bvec
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_Amp_Rad_sum3
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_ne_eI
import Theorems.hex_a2.hex_0c.Thm_GlobalTheory_Amp_Rad_wI_ne_esI
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
import Theorems.hex_0f.hex_68.Thm_GlobalTheory_Amp_UEmb_eI_ne_esI
import Theorems.hex_31.hex_f5.Thm_GlobalTheory_Amp_UEmb_esI_inj
import Theorems.hex_80.hex_32.Thm_GlobalTheory_Amp_UEmb_esI_ne_eI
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
private theorem apply_eq_ite_of_mulVec_bvec_eq_smul {g : Mat k r} {c : ℂ} {x : Fin (2 * r + k + 1)}
    (h : g *ᵥ bvec x = c • bvec x) (i : Fin (2 * r + k + 1)) : g i x = if i = x then c else 0 := by
  have e := congrFun h i
  rw [mulVec_bvec] at e
  rw [e]
  by_cases hi : i = x
  · subst hi; simp [bvec]
  · simp [bvec, Pi.single_apply, hi]
private theorem inv_eq_Hpk_mul_conjTranspose_mul_Hpk {g : Mat k r} (hg : g ∈ GG k r) : g⁻¹ = Hpk k r * gᴴ * Hpk k r := by
  apply Matrix.inv_eq_left_inv
  have h1 : gᴴ * Hpk k r * g = Hpk k r := hg
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, h1, H_sq]
private theorem Hpk_conj_apply_eI_eq_sum (g : Mat k r) (i : Fin (2 * r + k + 1)) (a : Fin r) :
    (Hpk k r * gᴴ * Hpk k r) i (eI k r a) = ∑ p, Hpk k r i p * star (g (esI k r a) p) := by
  rw [Matrix.mul_apply, sum3]
  simp only [H_ee, H_we, H_se, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply]
private theorem sum_mul_Hpk_eI_eq_apply_esI (f : Fin (2 * r + k + 1) → ℂ) (b : Fin r) :
    ∑ i, f i * Hpk k r i (eI k r b) = f (esI k r b) := by
  rw [sum3]; simp [H_ee, H_we, H_se]
private theorem sum_Hpk_wI_mul_eq_sg_mul (f : Fin (2 * r + k + 1) → ℂ) (n : Fin (k + 1)) :
    ∑ p, Hpk k r (wI k r n) p * f p = sg k n * f (wI k r n) := by
  rw [sum3]; simp [H_we, H_ww, H_ws]
private theorem sum_Hpk_eI_mul_eq_apply_esI (f : Fin (2 * r + k + 1) → ℂ) (x : Fin r) :
    ∑ p, Hpk k r (eI k r x) p * f p = f (esI k r x) := by
  rw [sum3]; simp [H_ee, H_ew, H_es]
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
theorem _root_.solution {j : ℕ} (hj : j ≤ r) {β : Fin r → ℕ} {c : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
    (h : IsNormal0 k r hj β c z z' g) :
    ∃ (σ : Equiv.Perm (Fin r)) (t : Fin r → ℂ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      (∀ a, (σ a).val < j ↔ a.val < j) ∧ (∀ a, β (σ a) = β a) ∧ (∀ a : Fin r, a.val < j → t a ≠ 0) ∧
      (∀ a a' : Fin r, a.val < j → a'.val < j → β a = β a' → ‖t a‖ = ‖t a'‖ ∧ (a < a' → σ a' < σ a)) ∧ M ∈ UH (Hb k) ∧
      HasBlocks g (c • Fj r j) (Matrix.of fun a b => if a.val < j ∧ b = σ a then (star (t a))⁻¹ else 0)
        (Matrix.of fun a b => if a.val < j ∧ b = σ a then t a else 0) M := by
  obtain ⟨hgG, hc, -, -, -, hXJ, hfix, hBA⟩ := h
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_perm hj β (Zr k r g) hBA
  set t : Fin r → ℂ := fun a => Zr k r g a (σ a) with ht
  have cE : ∀ b : Fin r, j ≤ b.val → ∀ i, g i (eI k r b) = if i = eI k r b then c else 0 :=
    fun b hb i => apply_eq_ite_of_mulVec_bvec_eq_smul (hfix b hb).1 i
  have cS : ∀ b : Fin r, j ≤ b.val → ∀ i, g i (esI k r b) = if i = esI k r b then c else 0 :=
    fun b hb i => apply_eq_ite_of_mulVec_bvec_eq_smul (hfix b hb).2 i
  have cL : ∀ b : Fin r, b.val < j → ∀ i, (∀ a : Fin r, a.val < j → i ≠ esI k r a) → g i (eI k r b) = 0 := by
    intro b hb i hi
    have e := apply_of_mem_XstJ (hXJ b hb).2 hi
    rwa [mulVec_bvec] at e
  have hinv := inv_eq_Hpk_mul_conjTranspose_mul_Hpk hgG
  have rSw : ∀ a : Fin r, a.val < j → ∀ n, g (esI k r a) (wI k r n) = 0 := by
    intro a ha n
    have h0 := apply_of_mem_XstJ (hXJ a ha).1 (i := wI k r n) (fun b _ => wI_ne_esI n b)
    rw [mulVec_bvec, hinv, Hpk_conj_apply_eI_eq_sum, sum_Hpk_wI_mul_eq_sg_mul] at h0
    have hs : sg k n ≠ 0 := by rw [sg]; split_ifs <;> norm_num
    have h1 := (mul_eq_zero.mp h0).resolve_left hs
    simpa using h1
  have rSs : ∀ a : Fin r, a.val < j → ∀ x, g (esI k r a) (esI k r x) = 0 := by
    intro a ha x
    have h0 := apply_of_mem_XstJ (hXJ a ha).1 (i := eI k r x) (fun b _ => eI_ne_esI x b)
    rw [mulVec_bvec, hinv, Hpk_conj_apply_eI_eq_sum, sum_Hpk_eI_mul_eq_apply_esI] at h0
    simpa using h0
  have rS : ∀ a : Fin r, a.val < j → ∀ p, g (esI k r a) p = if p = eI k r (σ a) then t a else 0 := by
    intro a ha p
    refine cases3 (P := fun p => g (esI k r a) p = if p = eI k r (σ a) then t a else 0) ?_ ?_ ?_ p
    · intro x
      by_cases hx : x = σ a
      · subst hx; simp [ht, Zr]
      · rw [if_neg (by rw [eI_inj]; exact hx)]
        by_cases hxj : x.val < j
        · exact (s3 a ha).2 x hxj hx
        · rw [cE x (by omega) (esI k r a), if_neg (esI_ne_eI a x)]
    · intro n; rw [if_neg (wI_ne_eI n (σ a)), rSw a ha n]
    · intro x; rw [if_neg (esI_ne_eI x (σ a)), rSs a ha x]
  have cLs : ∀ a : Fin r, a.val < j → ∀ i,
      star (g i (eI k r (σ a))) = if i = esI k r a then star (t a) else 0 := by
    intro a ha i
    have hσ : (σ a).val < j := (s1 a).mpr ha
    refine cases3 (P := fun i => star (g i (eI k r (σ a))) = if i = esI k r a then star (t a) else 0)
      ?_ ?_ ?_ i
    · intro x; rw [if_neg (eI_ne_esI x a), cL (σ a) hσ _ (fun a' _ => eI_ne_esI x a'), star_zero]
    · intro n; rw [if_neg (wI_ne_esI n a), cL (σ a) hσ _ (fun a' _ => wI_ne_esI n a'), star_zero]
    · intro x
      by_cases hxj : x.val < j
      · rw [rS x hxj]
        by_cases hxa : x = a
        · subst hxa; simp
        · rw [if_neg (by rw [eI_inj]; exact fun h => hxa (σ.injective h).symm),
            if_neg (by rw [esI_inj]; exact hxa), star_zero]
      · rw [cL (σ a) hσ _ (fun a' ha' h => hxj (by rw [esI_inj] at h; rw [h]; exact ha')),
          if_neg (by rw [esI_inj]; rintro rfl; exact hxj ha), star_zero]
  have rElo : ∀ a : Fin r, a.val < j → ∀ y, star (t a) * g (eI k r a) y = Hpk k r (eI k r (σ a)) y := by
    intro a ha y
    have e := pairing hgG (eI k r (σ a)) y
    simp only [cLs a ha] at e
    rw [← e]
    simp [esI_inj, eI_ne_esI, wI_ne_esI]
  have rEhi : ∀ a : Fin r, j ≤ a.val → ∀ y, star c * g (eI k r a) y = Hpk k r (esI k r a) y := by
    intro a ha y
    have e := pairing hgG (esI k r a) y
    have hs : ∀ i, star (g i (esI k r a)) = if i = esI k r a then star c else 0 := by
      intro i; rw [cS a ha]; split_ifs <;> simp
    simp only [hs] at e
    rw [← e]; simp [esI_inj, wI_ne_esI, eI_ne_esI]
  have rShi : ∀ a : Fin r, j ≤ a.val → ∀ y, star c * g (esI k r a) y = Hpk k r (eI k r a) y := by
    intro a ha y
    have e := pairing hgG (eI k r a) y
    have hs : ∀ i, star (g i (eI k r a)) = if i = eI k r a then star c else 0 := by
      intro i; rw [cE a ha]; split_ifs <;> simp
    simp only [hs] at e
    rw [← e]; simp [eI_inj, wI_ne_eI, esI_ne_eI]
  have hcc : star c * c = 1 := by
    have h1 := Complex.normSq_eq_conj_mul_self (z := c)
    rw [Complex.normSq_eq_norm_sq, hc] at h1
    simpa using h1.symm
  have solC : ∀ X Y : ℂ, star c * X = Y → X = c * Y := fun X Y h => by
    rw [← h, ← mul_assoc, mul_comm c, hcc, one_mul]
  have gEw : ∀ (a : Fin r) n, g (eI k r a) (wI k r n) = 0 := by
    intro a n
    by_cases ha : a.val < j
    · have e := rElo a ha (wI k r n); rw [H_ew] at e
      exact (mul_eq_zero.mp e).resolve_left (star_ne_zero.mpr (s3 a ha).1)
    · rw [solC _ _ (rEhi a (by omega) (wI k r n)), H_sw, mul_zero]
  have gSw : ∀ (a : Fin r) n, g (esI k r a) (wI k r n) = 0 := by
    intro a n
    by_cases ha : a.val < j
    · exact rSw a ha n
    · rw [solC _ _ (rShi a (by omega) (wI k r n)), H_ew, mul_zero]
  have hmul : g * (Hpk k r * gᴴ * Hpk k r) = 1 := by
    rw [← hinv]; exact Matrix.mul_nonsing_inv g (isUnit_det_of_mem hgG)
  have gWs : ∀ n (b : Fin r), g (wI k r n) (esI k r b) = 0 := by
    intro n b
    by_cases hb : j ≤ b.val
    · rw [cS b hb, if_neg (wI_ne_esI n b)]
    · obtain ⟨a, rfl⟩ := σ.surjective b
      have ha : a.val < j := (s1 a).mp (by omega)
      have e := congrFun (congrFun hmul (wI k r n)) (eI k r a)
      rw [Matrix.mul_apply, Matrix.one_apply_ne (wI_ne_eI n a)] at e
      have inner : ∀ i, (Hpk k r * gᴴ * Hpk k r) i (eI k r a) = Hpk k r i (eI k r (σ a)) * star (t a) := by
        intro i
        rw [Hpk_conj_apply_eI_eq_sum, Finset.sum_eq_single (eI k r (σ a))]
        · rw [rS a ha, if_pos rfl]
        · intro p _ hp; rw [rS a ha, if_neg hp, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [inner, ← mul_assoc] at e
      rw [← Finset.sum_mul, sum_mul_Hpk_eI_eq_apply_esI] at e
      exact (mul_eq_zero.mp e).resolve_right (star_ne_zero.mpr (s3 a ha).1)
  refine ⟨σ, t, Matrix.of fun m n => g (wI k r m) (wI k r n), s1, s2, fun a ha => (s3 a ha).1, s4, ?_, ?_⟩
  · show (_ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᴴ * Hb k * _ = Hb k
    ext m m'
    have e := pairing hgG (wI k r m) (wI k r m')
    simp only [gEw, gSw, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, H_ww] at e
    rw [Hb_apply, ← e, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_eq_single n]
    · simp [Hb_apply, Matrix.conjTranspose_apply, Matrix.of_apply, mul_assoc]
    · intro n' _ hn'; simp [Hb_apply, hn']
    · simp
  · refine ⟨?_, gEw, ?_, ?_, fun m n => rfl, gWs, ?_, gSw, ?_⟩
    · intro a b
      simp only [Matrix.smul_apply, Fj, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hb : j ≤ b.val
      · rw [cE b hb]
        by_cases hab : a = b
        · subst hab; simp [hb]
        · simp [eI_inj, hab]
      · rw [cL b (by omega) _ (fun a' _ => eI_ne_esI a a')]
        by_cases hab : a = b
        · subst hab; simp [hb]
        · simp [hab]
    · intro a b
      simp only [Matrix.of_apply]
      by_cases ha : a.val < j
      · have e := rElo a ha (esI k r b)
        rw [H_es] at e
        have hst : star (t a) ≠ 0 := star_ne_zero.mpr (s3 a ha).1
        rw [show g (eI k r a) (esI k r b) = (star (t a))⁻¹ * (if σ a = b then 1 else 0) by
          rw [← e, ← mul_assoc, inv_mul_cancel₀ hst, one_mul]]
        by_cases hb : b = σ a
        · subst hb; simp [ha]
        · rw [if_neg (fun h => hb h.symm), mul_zero, if_neg (fun h => hb h.2)]
      · rw [solC _ _ (rEhi a (by omega) (esI k r b)), H_ss, mul_zero]; simp [ha]
    · intro n b
      by_cases hb : j ≤ b.val
      · rw [cE b hb, if_neg (wI_ne_eI n b)]
      · exact cL b (by omega) _ (fun a' _ => wI_ne_esI n a')
    · intro a b
      simp only [Matrix.of_apply]
      by_cases ha : a.val < j
      · rw [rS a ha]
        by_cases hb : b = σ a
        · subst hb; simp [ha]
        · rw [if_neg (by rw [eI_inj]; exact hb)]; simp [hb]
      · rw [solC _ _ (rShi a (by omega) (eI k r b)), H_ee, mul_zero]; simp [ha]
    · intro a b
      simp only [Matrix.smul_apply, Fj, Matrix.diagonal_apply, smul_eq_mul]
      by_cases ha : a.val < j
      · rw [rSs a ha b]
        by_cases hab : a = b
        · subst hab; simp [show ¬ j ≤ a.val by omega]
        · simp [hab]
      · rw [solC _ _ (rShi a (by omega) (esI k r b)), H_es]
        by_cases hab : a = b
        · subst hab; simp [show j ≤ a.val by omega]
        · simp [hab]
end GlobalTheory.Amp.RConj
