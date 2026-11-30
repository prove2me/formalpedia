-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_res_agree_0c880254d25f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:21:28.896973+00:00
-- url     : https://prove2.me/submissions/9392ccfa-6ad8-4c30-926f-be6432288d17

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_30.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_card_zeroCell_9aefd6a4c345
import Theorems.hex_ae.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_comp_a6c1c994f831
import Theorems.hex_88.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_pair_3a8949ed3bc7
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
import Theorems.hex_6f.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_res_eq_of_cechD_51c1bf112f18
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
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] {z : KH.CechC S ι M 0}
    (hz : KH.cechD S ι M 0 z = 0) (I : ∀ k, Finset (ι k)) (A B : KH.Cell K ι 0) (hA : ∀ l, A.1 l ⊆ I l)
    (hB : ∀ l, B.1 l ⊆ I l) (k₀ : K) (hAB : ∀ l, l ≠ k₀ → A.1 l = B.1 l) :
    KH.cellRes S M A.1 I (z A) = KH.cellRes S M B.1 I (z B) := by
  classical
  by_cases hk : A.1 k₀ = B.1 k₀
  · have : A = B := Subtype.ext (funext fun l => by
      by_cases hl : l = k₀
      · rw [hl]; exact hk
      · exact hAB l hl)
    subst this; rfl
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (card_zeroCell A k₀)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (card_zeroCell B k₀)
  have hab : a ≠ b := fun h => hk (by rw [ha, hb, h])
  have hEne : ∀ l, (Function.update A.1 k₀ {a, b} l).Nonempty := by
    intro l
    by_cases hl : l = k₀
    · rw [hl, Function.update_self]; exact Finset.insert_nonempty _ _
    · rw [Function.update_of_ne hl]; exact A.2.1 l
  have hEsum : ∑ l, ((Function.update A.1 k₀ {a, b} l).card - 1) = 1 := by
    rw [Finset.sum_eq_single k₀]
    · rw [Function.update_self, Finset.card_pair hab]
    · intro l _ hl
      rw [Function.update_of_ne hl, card_zeroCell A l]; rfl
    · intro h; exact absurd (Finset.mem_univ k₀) h
  let E : KH.Cell K ι 1 := ⟨Function.update A.1 k₀ {a, b}, hEne, hEsum⟩
  have hAE : ∀ l, A.1 l ⊆ E.1 l := by
    intro l
    show A.1 l ⊆ Function.update A.1 k₀ {a, b} l
    by_cases hl : l = k₀
    · rw [hl, Function.update_self, ha]; simp
    · rw [Function.update_of_ne hl]
  have hBE : ∀ l, B.1 l ⊆ E.1 l := by
    intro l
    show B.1 l ⊆ Function.update A.1 k₀ {a, b} l
    by_cases hl : l = k₀
    · rw [hl, Function.update_self, hb]; simp
    · rw [Function.update_of_ne hl, hAB l hl]
  have hEI : ∀ l, E.1 l ⊆ I l := by
    intro l
    show Function.update A.1 k₀ {a, b} l ⊆ I l
    by_cases hl : l = k₀
    · rw [hl, Function.update_self]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hA _ (by rw [ha]; simp)
      · rw [Finset.mem_singleton] at hx; subst hx; exact hB _ (by rw [hb]; simp)
    · rw [Function.update_of_ne hl]; exact hA l
  have hA' : A.1 = Function.update E.1 k₀ {a} := by
    funext l
    show A.1 l = Function.update (Function.update A.1 k₀ {a, b}) k₀ {a} l
    by_cases hl : l = k₀
    · rw [hl, Function.update_self, ha]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
  have hB' : B.1 = Function.update E.1 k₀ {b} := by
    funext l
    show B.1 l = Function.update (Function.update A.1 k₀ {a, b}) k₀ {b} l
    by_cases hl : l = k₀
    · rw [hl, Function.update_self, hb]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, hAB l hl]
  obtain ⟨σ, hσ, hd⟩ := cechD_pair (S := S) (M := M) E k₀ a b hab (Function.update_self _ _ _) A B hA' hB'
  rw [← cellRes_comp (cellMon_mono hAE) (cellMon_mono hEI), ← cellRes_comp (cellMon_mono hBE) (cellMon_mono hEI),
    res_eq_of_cechD hσ (hd z) hz]
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
