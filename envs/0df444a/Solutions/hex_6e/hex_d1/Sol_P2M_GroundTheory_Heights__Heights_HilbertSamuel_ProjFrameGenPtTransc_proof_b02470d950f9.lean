-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGenPtTransc_proof_b02470d950f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:39:42.801228+00:00
-- url     : https://prove2.me/submissions/151eda40-0089-4401-b73a-8854add6b7bb

import Mathlib
import Definitions.hex_40.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGenPtTransc
import Definitions.hex_3c.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ProjFrameGraphChart
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Definitions.hex_56.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemSec
import Definitions.hex_a9.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameGenPtTransc
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_11.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_eq_zero_30e3482162cb
import Theorems.hex_9e.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d
import Theorems.hex_51.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_rename_inl_67b17265f8e2
import Theorems.hex_64.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_frame_ne_zero_70c72ecfdcd8
import Theorems.hex_39.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_11.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_X_mem_coordIdeal_iff
import Theorems.hex_01.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_coordIdeal_isPrime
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameGenPtTransc
open ProjFrameFibrePt
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameGenPtTransc
theorem _root_.solution : ProjFrameGenPtTransc.Statement := by
  intro D Ω _ _ κ _ x e _hA hF G
  classical
  have := coordIdeal_isPrime ℤ x
  rw [transcendental_iff]
  intro q hq
  have hc : ∀ n, ∃ g : MvPolynomial (Ix κ) ℤ,
      aeval (fun p : Ix κ => G.x' (aV D p.2)) g = ((q.coeff n : _) : G.Φ') := by
    intro n
    have h : ((q.coeff n : _) : G.Φ') ∈
        (aeval (fun p : Ix κ => G.x' ⟨Sum.inl p.1, p.2⟩) : MvPolynomial (Ix κ) ℤ →ₐ[ℤ] G.Φ').range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (q.coeff n).2
    obtain ⟨g, hg⟩ := h
    exact ⟨g, hg⟩
  choose g hg using hc
  have hFΓ : (∑ n ∈ q.support, rename (fun p : Ix κ => aV D p.2) (g n) * X (bV κ 0) ^ n) ∈ graphP x e := by
    have key : ∀ F, aeval G.x' F = 0 → F ∈ graphP x e := fun F h => by
      rw [graphP, ← G.genericFibre_ker_target, RingHom.mem_ker]; exact h
    refine key _ ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hq
    rw [← hq, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, aeval_X, aeval_rename]
    exact congrArg (· * _) (hg n)
  replace hFΓ : graphMap (coordIdeal ℤ x) (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e))
      (∑ n ∈ q.support, rename (fun p : Ix κ => aV D p.2) (g n) * X (bV κ 0) ^ n) = 0 := hFΓ
  rw [map_sum] at hFΓ
  simp only [map_mul, map_pow, graphMap_rename_inl, graphMap_inr, ProjFrameGraph.linForm_projMat] at hFΓ
  simp only [mul_pow, ← mul_assoc, ← C_pow, ← C_mul] at hFΓ
  have hX : Ideal.Quotient.mk (coordIdeal ℤ x) (X (e 0)) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, X_mem_coordIdeal_iff]
    exact ProjFrameGraph.frame_ne_zero hF 0
  have hcoef : ∀ m, q.coeff m = 0 := by
    intro m
    by_cases hm : m ∈ q.support
    · have h1 := congrArg (coeff (Finsupp.single () m)) hFΓ
      rw [coeff_sum, coeff_zero, Finset.sum_eq_single m] at h1
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one] at h1
        have h2 := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hX)
        rw [Ideal.Quotient.eq_zero_iff_mem] at h2
        have h3 := aeval_inl_eq_zero G h2
        rw [hg m] at h3
        exact Subtype.ext h3
      · intro n _ hn
        rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
        intro h
        exact hn (Finsupp.single_injective () h)
      · intro h
        exact absurd hm h
    · exact Polynomial.notMem_support_iff.1 hm
  exact Polynomial.ext fun m => by rw [hcoef m, Polynomial.coeff_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameGenPtTransc
