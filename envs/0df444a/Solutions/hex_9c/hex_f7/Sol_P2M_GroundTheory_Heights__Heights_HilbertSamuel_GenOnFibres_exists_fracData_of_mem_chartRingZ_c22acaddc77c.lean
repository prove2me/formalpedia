-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_exists_fracData_of_mem_chartRingZ_c22acaddc77c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:31.787952+00:00
-- url     : https://prove2.me/submissions/1159434f-35ad-46cd-8e09-1aea7ce352a2

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_00.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_C_081f4129bd92
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_b7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
import Theorems.hex_5b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_X_15a021df7335
import Theorems.hex_bb.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_cmon_50792c0939e4
import Theorems.hex_04.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
import Theorems.hex_63.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_pow_add_a2d201265ddb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Ω}
    (hs : s ∈ chartRingZ y c) : ∃ e F, FracData y c s 0 e F := by
  classical
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨k, i⟩, rfl⟩ := hx
    refine ⟨Pi.single k 1, X ⟨k, i⟩, Pi.single k 1, homog_X k i, fun _ => by simp, ?_⟩
    have hprod : ∏ k', y ⟨k', c k'⟩ ^ (Pi.single k 1 : K → ℕ) k' = y ⟨k, c k⟩ := by
      rw [Finset.prod_eq_single k (fun k' _ hk' => by simp [Pi.single_apply, hk'])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [hprod, aeval_X]
    field_simp [hc k]
  | algebraMap r =>
    exact ⟨0, C r, 0, homog_C r, fun _ => by simp, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨e1, F1, d1, hF1, hd1, hv1⟩ := hx
    obtain ⟨e2, F2, d2, hF2, hd2, hv2⟩ := hz
    have h1 : d1 = e1 := funext fun k => by have := hd1 k; simp only [Pi.zero_apply, add_zero] at this; omega
    have h2 : d2 = e2 := funext fun k => by have := hd2 k; simp only [Pi.zero_apply, add_zero] at this; omega
    subst h1 h2
    refine ⟨d1 + d2, F1 * cmon c d2 + F2 * cmon c d1, d1 + d2, ?_, fun k => by simp, ?_⟩
    · refine homog_add (homog_mul hF1 (homog_cmon c d2)) ?_
      rw [add_comm d1 d2]
      exact homog_mul hF2 (homog_cmon c d1)
    · rw [map_add, map_mul, map_mul, hv1, hv2, aeval_cmon, aeval_cmon, prod_pow_add]
      ring
  | mul x z _ _ hx hz =>
    obtain ⟨e1, F1, d1, hF1, hd1, hv1⟩ := hx
    obtain ⟨e2, F2, d2, hF2, hd2, hv2⟩ := hz
    refine ⟨e1 + e2, F1 * F2, d1 + d2, homog_mul hF1 hF2, fun k => ?_, ?_⟩
    · have h1 := hd1 k
      have h2 := hd2 k
      simp only [Pi.zero_apply, add_zero] at h1 h2 ⊢
      simp only [Pi.add_apply, Nat.cast_add]
      omega
    · rw [map_mul, hv1, hv2, prod_pow_add]
      ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
