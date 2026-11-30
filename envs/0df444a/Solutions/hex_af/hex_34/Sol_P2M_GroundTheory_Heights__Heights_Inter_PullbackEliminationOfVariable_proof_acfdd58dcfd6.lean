-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PullbackEliminationOfVariable_proof_acfdd58dcfd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:31:32.930683+00:00
-- url     : https://prove2.me/submissions/866f35d0-9777-447e-971f-337c0c60668d

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Theorems.hex_a9.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_isMultiHomog_of_pullWeight_7055f7288bee
import Theorems.hex_4b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_homog_f69c8a27877a
import Theorems.hex_6a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_eval_eq_zero_9e93926dd36b
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_prod_c3a54fd3ed96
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open PullbackElimination
namespace GroundTheory.Heights₂.Heights.Inter
namespace PullbackEliminationOfVariable
theorem _root_.solution : PullbackEliminationOfVariable.Statement := by
  classical
  intro K _ ι _ K' _ ι' _ κ v P' J' n hv hP' hQ hJ hJP
  obtain ⟨S, hS, rfl⟩ := hJ
  obtain ⟨g, hgS, hgP⟩ : ∃ g ∈ S, g ∉ P' := by
    by_contra h
    push_neg at h
    exact hJP (Ideal.span_le.mpr h)
  obtain ⟨d, hg⟩ := hS g hgS
  have : P'.IsPrime := hP'.2.1.1
  have hQp : (imageZ v P').IsPrime := Ideal.IsPrime.comap _
  have key : ∀ c : (∀ k', ι' k'), (∀ k', (X ⟨k', c k'⟩ : MRing ι') ∉ P') →
      ∃ (h : MRing ι) (a : K → ℕ), IsMultiHomog h a ∧ h ∉ imageZ v P' ∧
        ∀ z' ∈ mcPts P', eval z' (map (Int.castRingHom ℂ) g) = 0 → (∀ k', z' ⟨k', c k'⟩ ≠ 0) →
          eval (fun p => z' (v p)) (map (Int.castRingHom ℂ) h) = 0 := by
    intro c hc
    obtain ⟨r, a, D, ha0, hhom, hE⟩ := exists_elim_homog hv hP' hQ hg hgP c hc
    exact ⟨a 0, fun k => D (κ k), isMultiHomog_of_pullWeight hv hhom, ha0,
      fun z' hz' hgz hz => eval_eq_zero c hE hz' hgz hz⟩
  choose! hc ac hhom hnot hvan using key
  let good := Finset.univ.filter (fun c : (∀ k', ι' k') => ∀ k', (X ⟨k', c k'⟩ : MRing ι') ∉ P')
  refine ⟨∏ c ∈ good, hc c, ∑ c ∈ good, ac c,
    AvoidRing.isMultiHomog_prod _ _ _ fun c hcg => hhom c (Finset.mem_filter.mp hcg).2, ?_, ?_⟩
  · intro hmem
    obtain ⟨c, hcg, hc'⟩ := (hQp.prod_mem_iff).mp hmem
    exact hnot c (Finset.mem_filter.mp hcg).2 hc'
  · intro z' hz' hzJ
    choose e he using hz'.1
    have hgood : ∀ k', (X ⟨k', e k'⟩ : MRing ι') ∉ P' := fun k' hX =>
      he k' (by simpa using hz'.2 _ hX)
    have h1 := hvan e hgood z' hz' (hzJ.2 g (Ideal.subset_span hgS)) he
    rw [map_prod, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩) h1
end PullbackEliminationOfVariable
end GroundTheory.Heights₂.Heights.Inter
