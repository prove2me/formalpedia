-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_update_3679c7c79170
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:26.355424+00:00
-- url     : https://prove2.me/submissions/e52415ae-a6b5-4121-9fcb-8c24e9ad1b46

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
import Theorems.hex_46.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_pair_90a33b509370
import Theorems.hex_53.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evHom_cellRes_ea85e23a3233
import Theorems.hex_20.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_39b4231eaaa4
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
theorem _root_.solution (z : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0)
    (hz : KH.cechD ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0 z = 0) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (k₀ : K) (b : ι k₀) (hb : y ⟨k₀, b⟩ ≠ 0) : val y z (Function.update c k₀ b) = val y z c := by
  classical
  by_cases hbc : b = c k₀
  · subst hbc; rw [Function.update_eq_self]
  · have hc' : ∀ k, y ⟨k, Function.update c k₀ b k⟩ ≠ 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk; rw [Function.update_self]; exact hb
      · rw [Function.update_of_ne hk]; exact hc k
    have hI : NonzeroOn y (pairCell c k₀ b hbc).1 := by
      intro k i hi
      by_cases hk : k = k₀
      · subst hk
        simp only [pairCell, Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hc _
        · exact hb
      · simp only [pairCell, Function.update_of_ne hk, Finset.mem_singleton] at hi
        rw [hi]; exact hc k
    have hs1 : ∀ k, (chartCell c).1 k ⊆ (pairCell c k₀ b hbc).1 k := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp [chartCell, pairCell]
      · simp [chartCell, pairCell, Function.update_of_ne hk]
    have hs2 : ∀ k, (chartCell (Function.update c k₀ b)).1 k ⊆ (pairCell c k₀ b hbc).1 k := by
      intro k
      by_cases hk : k = k₀
      · subst hk; simp [chartCell, pairCell]
      · simp [chartCell, pairCell, Function.update_of_ne hk]
    have h1 := congrArg (evHom y _ hI) (res_eq_pair c k₀ b hbc hz)
    rw [evHom_cellRes y hs1 hI (nonzeroOn_chart y hc), evHom_cellRes y hs2 hI (nonzeroOn_chart y hc')] at h1
    rw [val_eq y z hc', val_eq y z hc]
    exact h1.symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
