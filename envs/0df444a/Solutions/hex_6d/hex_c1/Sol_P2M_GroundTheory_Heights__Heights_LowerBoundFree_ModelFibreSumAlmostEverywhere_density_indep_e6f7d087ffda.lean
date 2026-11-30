-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_density_indep_e6f7d087ffda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:43:44.94214+00:00
-- url     : https://prove2.me/submissions/adba7cb8-2dc5-46cc-9fa3-6dd750792d1b

import Mathlib
import Definitions.hex_15.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeFibres
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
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
import Theorems.hex_41.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_coord
import Theorems.hex_3e.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_cxHessian_add_re
import Theorems.hex_a5.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_cxHessian_congr
import Theorems.hex_be.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eq_bsmul_of_segre_eq
import Theorems.hex_95.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pot_contDiffAt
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
theorem _root_.solution {L : HermLine ι} (hL : IsSmoothHerm L) (r : ℝ)
    {γ γ' : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {y : Fin e → ℂ}
    (hγ : AnalyticAt ℂ γ y) (hγ' : AnalyticAt ℂ γ' y) (hy : ∀ k, ∃ i, γ y ⟨k, i⟩ ≠ 0)
    (hseg : (fun y' => segre (γ y')) =ᶠ[𝓝 y] fun y' => segre (γ' y')) :
    maDensity (fun (_ : Fin e) y' => r * Real.log (L.h (γ y'))) y =
      maDensity (fun (_ : Fin e) y' => r * Real.log (L.h (γ' y'))) y := by
  choose i0 hi0 using hy
  set c : K → (Fin e → ℂ) → ℂ := fun k y' => γ' y' ⟨k, i0 k⟩ / γ y' ⟨k, i0 k⟩ with hc_def
  have hcont : ∀ᶠ y' in 𝓝 y, ∀ k, γ y' ⟨k, i0 k⟩ ≠ 0 :=
    eventually_all.mpr fun k => (analyticAt_coord hγ ⟨k, i0 k⟩).continuousAt.eventually_ne (hi0 k)
  have hrel : ∀ᶠ y' in 𝓝 y, (∀ k, c k y' ≠ 0) ∧ γ' y' = bsmul (fun k => c k y') (γ y') := by
    filter_upwards [hcont, hseg] with y' h1 h2
    obtain ⟨h3, h4⟩ := eq_bsmul_of_segre_eq i0 h1 h2
    exact ⟨fun k => div_ne_zero (h3 k) (h1 k), h4⟩
  obtain ⟨hc0, -⟩ := hrel.self_of_nhds
  have hcan : ∀ k, AnalyticAt ℂ (c k) y := fun k =>
    (analyticAt_coord hγ' ⟨k, i0 k⟩).div (analyticAt_coord hγ ⟨k, i0 k⟩) (hi0 k)
  have hH : cxHessian (fun y' => r * Real.log (L.h (γ' y'))) y =
      cxHessian (fun y' => r * Real.log (L.h (γ y'))) y := by
    set G : (Fin e → ℂ) → ℂ := fun y' => ∑ k, ((r * (L.a k : ℝ) : ℝ) : ℂ) * Complex.log (c k y' / c k y)
    set C : ℝ := ∑ k, r * (L.a k : ℝ) * Real.log ‖c k y‖
    have hGan : AnalyticAt ℂ G y := by
      refine Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ?_
      refine ((hcan k).div analyticAt_const (hc0 k)).clog ?_
      show c k y / c k y ∈ Complex.slitPlane
      rw [div_self (hc0 k)]
      exact Complex.one_mem_slitPlane
    have heq : (fun y' => r * Real.log (L.h (γ' y'))) =ᶠ[𝓝 y]
        fun y' => r * Real.log (L.h (γ y')) + (G y').re + C := by
      filter_upwards [hrel, hcont] with y' ⟨hc, hr⟩ hγ0
      have hpos : 0 < L.h (γ y') := L.pos _ fun k => ⟨i0 k, hγ0 k⟩
      have hsm : L.h (bsmul (fun k => c k y') (γ y')) = (∏ k, ‖c k y'‖ ^ L.a k) * L.h (γ y') :=
        L.smul _ _ hc
      have hne : ∀ k, ‖c k y'‖ ^ L.a k ≠ 0 := fun k => zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc k))
      have hterm : ∀ k, ((((r * (L.a k : ℝ)) : ℝ) : ℂ) * Complex.log (c k y' / c k y)).re =
          r * (L.a k : ℝ) * Real.log ‖c k y'‖ - r * (L.a k : ℝ) * Real.log ‖c k y‖ := by
        intro k
        rw [Complex.re_ofReal_mul, Complex.log_re, norm_div,
          Real.log_div (norm_ne_zero_iff.mpr (hc k)) (norm_ne_zero_iff.mpr (hc0 k)), mul_sub]
      simp only [G, C]
      rw [hr, hsm, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k _ => hne k) hpos.ne',
        Real.log_prod (fun k _ => hne k), Complex.re_sum]
      simp only [Real.log_zpow, hterm, Finset.sum_sub_distrib]
      rw [mul_add, Finset.mul_sum]
      simp only [← mul_assoc]
      ring
    rw [cxHessian_congr heq, cxHessian_add_re (φ := fun y' => r * Real.log (L.h (γ y'))) C
      (contDiffAt_const.mul (pot_contDiffAt hL hγ fun k => ⟨i0 k, hi0 k⟩)) hGan]
  simp only [maDensity, hH]
end GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
