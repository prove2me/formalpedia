-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_pair_3a8949ed3bc7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:34.008468+00:00
-- url     : https://prove2.me/submissions/a88c53d8-b494-4f88-81a9-aa94d59a5ec3

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] (E : KH.Cell K ι 1) (k₀ : K)
    (a b : ι k₀) (hab : a ≠ b) (hE : E.1 k₀ = {a, b}) (A B : KH.Cell K ι 0)
    (hA : A.1 = Function.update E.1 k₀ {a}) (hB : B.1 = Function.update E.1 k₀ {b}) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ f : KH.CechC S ι M 0,
      KH.cechD S ι M 0 f E = σ • (KH.cellRes S M A.1 E.1 (f A) - KH.cellRes S M B.1 E.1 (f B)) := by
  classical
  have hne : ∀ k, (E.1 k).Nonempty := E.2.1
  have hsum : ∑ k, ((E.1 k).card - 1) = 1 := E.2.2
  have hpos : ∀ k, 1 ≤ (E.1 k).card := fun k => Finset.card_pos.mpr (hne k)
  have hcard₀ : (E.1 k₀).card = 2 := by rw [hE]; exact Finset.card_pair hab
  have hother : ∀ l, l ≠ k₀ → (E.1 l).card = 1 := by
    intro l hl
    have h2 := Finset.sum_le_sum_of_subset (f := fun k => (E.1 k).card - 1) (Finset.subset_univ {l, k₀})
    rw [Finset.sum_pair hl] at h2
    have h3 := h2.trans hsum.le
    have := hpos l
    omega
  have hface : ∀ i ∈ E.1 k₀, (∀ l, (Function.update E.1 k₀ ((E.1 k₀).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update E.1 k₀ ((E.1 k₀).erase i) l).card - 1) = 0 := by
    intro i hi
    have hc : ((E.1 k₀).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hcard₀]
    refine ⟨fun l => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · by_cases hl : l = k₀
      · subst hl; rw [Function.update_self]; exact Finset.card_pos.mp (by omega)
      · rw [Function.update_of_ne hl]; exact hne l
    · by_cases hl : l = k₀
      · subst hl; rw [Function.update_self, hc]; rfl
      · rw [Function.update_of_ne hl, hother l hl]; rfl
  have ha : a ∈ E.1 k₀ := by rw [hE]; simp
  have hb : b ∈ E.1 k₀ := by rw [hE]; simp
  have hsign : KH.faceSign E.1 k₀ a = -KH.faceSign E.1 k₀ b := by
    unfold KH.faceSign
    rcases lt_or_gt_of_ne hab with h | h
    · have e₁ : ((E.1 k₀).filter (· < a)).card = 0 := by
        rw [hE]; simp [Finset.filter_insert, Finset.filter_singleton, h.not_gt]
      have e₂ : ((E.1 k₀).filter (· < b)).card = 1 := by
        rw [hE]; simp [Finset.filter_insert, Finset.filter_singleton, h]
      rw [e₁, e₂]; ring
    · have e₁ : ((E.1 k₀).filter (· < a)).card = 1 := by
        rw [hE]; simp [Finset.filter_insert, Finset.filter_singleton, h]
      have e₂ : ((E.1 k₀).filter (· < b)).card = 0 := by
        rw [hE]; simp [Finset.filter_insert, Finset.filter_singleton, h.not_gt]
      rw [e₁, e₂]; ring
  have key : ∀ (f : KH.CechC S ι M 0) (C C' : KH.Cell K ι 0), C = C' →
      KH.cellRes S M C.1 E.1 (f C) = KH.cellRes S M C'.1 E.1 (f C') := by
    rintro f C _ rfl; rfl
  have eA : (⟨_, hface b hb⟩ : KH.Cell K ι 0) = A := by
    apply Subtype.ext
    show Function.update E.1 k₀ ((E.1 k₀).erase b) = A.1
    rw [hA, hE, Finset.pair_comm, Finset.erase_insert (by simpa using hab.symm)]
  have eB : (⟨_, hface a ha⟩ : KH.Cell K ι 0) = B := by
    apply Subtype.ext
    show Function.update E.1 k₀ ((E.1 k₀).erase a) = B.1
    rw [hB, hE, Finset.erase_insert (by simpa using hab)]
  refine ⟨KH.faceSign E.1 k₀ b, by unfold KH.faceSign; exact neg_one_pow_eq_or ℤ _, fun f => ?_⟩
  change (∑ k : K, ∑ i ∈ E.1 k, _ :
    KH.CechC S ι M 0 →ₗ[MRingOver S ι] LocalizedModule (KH.cellMon S E.1) M) f = _
  rw [Finset.sum_eq_single k₀, Finset.sum_eq_add_of_mem a b ha hb hab, dif_pos (hface a ha),
    dif_pos (hface b hb)]
  · rw [hsign, LinearMap.add_apply]
    change (-KH.faceSign E.1 k₀ b) • KH.cellRes S M _ E.1 (f ⟨_, hface a ha⟩) +
      KH.faceSign E.1 k₀ b • KH.cellRes S M _ E.1 (f ⟨_, hface b hb⟩) = _
    rw [key f _ _ eA, key f _ _ eB]
    generalize KH.faceSign E.1 k₀ b = σ
    generalize KH.cellRes S M A.1 E.1 (f A) = x
    generalize KH.cellRes S M B.1 E.1 (f B) = y
    have alg : ∀ {N : Type _} [AddCommGroup N] (σ : ℤ) (x y : N), -σ • y + σ • x = σ • (x - y) := by
      intros; rw [smul_sub, neg_smul, neg_add_eq_sub]
    exact alg σ x y
  · intro i hi hne'
    have : i = a ∨ i = b := by rw [hE] at hi; simpa using hi
    tauto
  · intro l _ hl
    refine Finset.sum_eq_zero fun i hi => dif_neg fun h => ?_
    have := (h.1 l)
    rw [Function.update_self, ← Finset.card_pos, Finset.card_erase_of_mem hi, hother l hl] at this
    omega
  · intro h; exact absurd (Finset.mem_univ k₀) h
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
