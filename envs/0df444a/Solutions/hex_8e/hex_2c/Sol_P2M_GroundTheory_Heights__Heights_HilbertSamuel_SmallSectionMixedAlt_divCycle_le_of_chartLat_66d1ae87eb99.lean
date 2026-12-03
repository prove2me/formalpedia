-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_le_of_chartLat_66d1ae87eb99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:44:22.891151+00:00
-- url     : https://prove2.me/submissions/f14db97b-c7aa-4c95-a724-92e5c7109458

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
import Theorems.hex_21.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_mul_737388025274
import Theorems.hex_e0.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_sub_52aff60cb9aa
import Theorems.hex_e8.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_coordProd_c86928514431
import Theorems.hex_89.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_aeval_coordProd_b436baa30d7e
import Theorems.hex_7d.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_aeval_eq_zero_of_mem_50a393583381
import Theorems.hex_51.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_mem_of_aeval_eq_zero_872952f1a992
import Theorems.hex_64.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_coord_ne_zero_64fc525171a5
import Theorems.hex_a6.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_exists_chartForm_a0c63650fc09
import Theorems.hex_e6.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_apply_of_not_mem_92cd1b32dd8c
import Theorems.hex_fa.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_congr_2c00ac6f672b
import Theorems.hex_25.hex_05.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_sup_span_eq_of_sub_mem_8e84b3bf9336
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_e1.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Inter_divCycle_mul__11ca9266f184
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
theorem _root_.solution {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} (hP : (mCoordIdeal y).IsPrime)
    {a : K → ℤ} {n : ℕ} {s : Ω} (hs : s ∈ chartLat y a n) (hs0 : s ≠ 0) {f g : MRing ι} {α β : K → ℕ}
    (hf : IsMultiHomog f α) (hg : IsMultiHomog g β) (hαβ : ∀ k, (α k : ℤ) = β k + n * a k)
    (hfg : aeval y f = s * aeval y g) (hg0 : aeval y g ≠ 0) :
    divCycle (mCoordIdeal y) g ≤ divCycle (mCoordIdeal y) f := by
  classical
  rw [Finsupp.le_iff]
  intro W _
  by_cases hW : W ∈ divSupp (mCoordIdeal y) g
  swap
  · rw [divCycle_apply_of_not_mem hW]
    exact Nat.zero_le _
  have hWp : W.IsPrime := hW.1.1.1
  have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hW.1.1.2
  choose c' hc' using hW.2
  have hy' : ∀ k, y ⟨k, c' k⟩ ≠ 0 := fun k => coord_ne_zero y fun h => hc' k (hPW h)
  obtain ⟨d', δ', e', he', hδ', hv'⟩ := exists_chartForm y a n hs c' hy'
  obtain ⟨X', hX', hyX, hXW⟩ : ∃ X' : MRing ι, IsMultiHomog X' d' ∧ aeval y X' = ∏ k, y ⟨k, c' k⟩ ^ d' k ∧
      X' ∉ W := by
    refine ⟨∏ k, (X ⟨k, c' k⟩ : MRing ι) ^ d' k, isMultiHomog_coordProd c' d', aeval_coordProd y c' d', ?_⟩
    intro h
    obtain ⟨k, -, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hWp)).mp h
    exact hc' k (hWp.mem_of_pow_mem _ hk)
  have hyX0 : aeval y X' ≠ 0 := by
    rw [hyX]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hy' k)
  have hdeg : β + δ' = α + d' := by
    funext k
    have h1 := hαβ k
    have h2 := hδ' k
    simp only [Pi.add_apply]
    omega
  have hmem : f * X' - g * e' ∈ mCoordIdeal y := by
    refine mem_of_aeval_eq_zero y (isMultiHomog_sub (isMultiHomog_mul hf hX') ?_) ?_
    · rw [← hdeg]
      exact isMultiHomog_mul hg he'
    · rw [map_sub, map_mul, map_mul, hfg, hv', hyX]
      ring
  have hnot : ∀ t : MRing ι, aeval y t ≠ 0 → t ∉ mCoordIdeal y := fun t ht h =>
    ht (aeval_eq_zero_of_mem y h)
  have hf0 : aeval y f ≠ 0 := by rw [hfg]; exact mul_ne_zero hs0 hg0
  have he0 : aeval y e' ≠ 0 := by
    rw [hv']
    exact mul_ne_zero hs0 (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hy' k))
  have key := divCycle_congr (sup_span_eq_of_sub_mem hmem)
  rw [GroundTheory.Heights₂.Heights.Inter.divCycle_mul' hP (hnot f hf0) (hnot X' hyX0),
    GroundTheory.Heights₂.Heights.Inter.divCycle_mul' hP (hnot g hg0) (hnot e' he0)] at key
  have hW' := congrArg (fun F : Ideal (MRing ι) →₀ ℕ => F W) key
  simp only [Finsupp.add_apply] at hW'
  have hX0 : divCycle (mCoordIdeal y) X' W = 0 :=
    divCycle_apply_of_not_mem fun h => hXW (h.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  omega
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
