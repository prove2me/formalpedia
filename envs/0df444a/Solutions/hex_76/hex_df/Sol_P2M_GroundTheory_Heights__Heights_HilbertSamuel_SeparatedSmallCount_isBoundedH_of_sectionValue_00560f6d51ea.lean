-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_isBoundedH_of_sectionValue_00560f6d51ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:49:32.29148+00:00
-- url     : https://prove2.me/submissions/fea98edf-efdd-4b1b-8e79-6f67c0a9c231

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
import Theorems.hex_b7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_eval_cross_02ad76694990
import Theorems.hex_5a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_sectionValue_eq_667316b24e51
import Theorems.hex_30.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_exists_isSectionValue_b613f51c7706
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
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {s : Ω} {c : ℝ}
    (hs : s ∈ chartLat y A.a τ)
    (hc : ∀ z ∈ mcPts (mCoordIdeal y), ‖sectionValue y A.a τ s z‖ ≤ c * A.h z ^ τ) :
    IsBoundedH (mCoordIdeal y) y A τ c s := by
  intro dg dh g h z hg hh hd he hz
  by_cases hz0 : eval z (map (Int.castRingHom ℂ) h) = 0
  · obtain ⟨v, dg1, dh1, g1, h1, hg1, hh1, hd1, he1, hz1, -⟩ := exists_isSectionValue hs hz
    have hx := eval_cross hg hh hg1 hh1 hd hd1 he he1 hz
    rw [hz0, mul_zero] at hx
    have hg0 : eval z (map (Int.castRingHom ℂ) g) = 0 := (mul_eq_zero.1 hx).resolve_right hz1
    rw [hg0, hz0]
    simp
  · have hv := sectionValue_eq hz ⟨dg, dh, g, h, hg, hh, hd, he, hz0, rfl⟩
    have h1 := hc z hz
    rw [hv, norm_div, div_le_iff₀ (norm_pos_iff.2 hz0)] at h1
    exact h1.trans_eq (by ring)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
