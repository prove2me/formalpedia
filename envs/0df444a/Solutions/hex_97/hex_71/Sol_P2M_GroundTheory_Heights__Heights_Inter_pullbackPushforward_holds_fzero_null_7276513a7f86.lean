-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_fzero_null_7276513a7f86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:34.12139+00:00
-- url     : https://prove2.me/submissions/a8c61a38-c0cd-46a9-94f5-01a6bbde4c89

import Mathlib
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ab.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullWMemFibre
import Definitions.hex_ae.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullBad
import Definitions.hex_94.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_HasStrictFDerivAtEquiv
import Theorems.hex_86.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_hasStrictFDerivAt_equiv_cba9f8ca6ee6
import Theorems.hex_66.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_eval_lift_eq_zero_iff_a992e61efe8a
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_2a.hex_93.Thm_ReciprocityTheory_AnForm_volume_eq_zero_of_locally_in_analytic_zero_set
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_96.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_brQ
import Theorems.hex_fe.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_eval_poly
import Theorems.hex_63.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_lift_chart
import Theorems.hex_f1.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_segre_lift
import Theorems.hex_f5.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brW_mem_fibre
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
import Theorems.hex_fd.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_projB_null
import Theorems.hex_a1.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_psi0_null
import Theorems.hex_28.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_Geo_psi_lift_eq
import Theorems.hex_0c.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ram_null
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}
namespace GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
theorem _root_.solution (hP' : IsArithVar P' (n + 1)) {f : MRing ι'} {a : K' → ℕ} (hf : IsMultiHomog f a)
    (hfP : f ∉ P') (j : Fin R.A.n) :
    volume ((R.A.chart j).target ∩
      (R.A.chart j).symm ⁻¹' {x | eval (R.lift x x) (map (Int.castRingHom ℂ) f) = 0}) = 0 := by
  classical
  obtain ⟨Ψ', hΨ'⟩ := goodProjExists K' ι' P' n hP'
  have hJf : IsMultiHomogIdeal (Ideal.span {f}) :=
    ⟨{f}, fun g hg => ⟨a, by rw [Set.mem_singleton_iff.mp hg]; exact hf⟩, rfl⟩
  have hJP : ¬ Ideal.span {f} ≤ P' := fun h => hfP (h (Ideal.subset_span rfl))
  have hnull := projB_null Ψ' hP' hΨ' hJf hJP
  apply ReciprocityTheory.AnForm.volume_eq_zero_of_locally_in_analytic_zero_set
  rintro u0 ⟨hu0, -⟩
  set x0 := (R.A.chart j).symm u0
  set V := (R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' R.U x0 with hVdef
  have hV : IsOpen V := (R.A.chart j).isOpen_inter_preimage_symm (R.isOpen_U x0)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV u0 ⟨hu0, R.mem_U x0⟩
  set g : (Fin n → ℂ) → ℂ := fun u => eval (R.lift x0 ((R.A.chart j).symm u))
    (map (Int.castRingHom ℂ) f) with hgdef
  have hga : AnalyticOnNhd ℂ g V := fun u hu =>
    analyticAt_eval_poly _ fun p => analyticAt_pi_iff.mp (analyticAt_lift_chart R x0 j hu) p
  refine ⟨Metric.ball u0 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball u0 r).isPreconnected, g, hga.mono hball, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    set N := ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | Ψ' (segre (R.lift x x)) 0 = 0}) ∪
      ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | Ψ' (segre (R.lift x x)) 0 ≠ 0 ∧
        ∃ k, x ∈ (R.A.chart k).source ∧
          LinearMap.det (fderiv ℂ (brQ R Ψ' ∘ (R.A.chart k).symm) (R.A.chart k x) :
            (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = 0}) with hNdef
    have hN : volume N = 0 :=
      measure_union_null (psi0_null R Ψ' hP' hΨ' j) (ram_null R Ψ' hP' hΨ' j)
    obtain ⟨u1, hu1B, hu1N⟩ : ∃ u1 ∈ Metric.ball u0 r, u1 ∉ N := by
      by_contra h
      push Not at h
      exact (Metric.measure_ball_pos volume u0 hr).ne' (measure_mono_null h hN)
    have hu1t : u1 ∈ (R.A.chart j).target := (hball hu1B).1
    set x1 := (R.A.chart j).symm u1
    have hx1 : x1 ∈ (R.A.chart j).source := (R.A.chart j).map_target hu1t
    have hcx1 : R.A.chart j x1 = u1 := (R.A.chart j).right_inv hu1t
    have h01 : Ψ' (segre (R.lift x1 x1)) 0 ≠ 0 := fun h => hu1N (Or.inl ⟨hu1t, h⟩)
    have hdet1 : LinearMap.det (fderiv ℂ (brQ R Ψ' ∘ (R.A.chart j).symm) u1 :
        (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≠ 0 := by
      intro h
      exact hu1N (Or.inr ⟨hu1t, h01, j, hx1, by rw [hcx1]; exact h⟩)
    have hQa : AnalyticAt ℂ (brQ R Ψ' ∘ (R.A.chart j).symm) u1 := by
      have := analyticAt_brQ R Ψ' x1 j hx1 h01
      rwa [hcx1] at this
    obtain ⟨e, he⟩ := hasStrictFDerivAt_equiv hQa hdet1
    have hcont0 : ContinuousOn (fun u => Ψ' (segre (R.lift x0 ((R.A.chart j).symm u))) 0) V :=
      fun u hu => (analyticAt_pi_iff.mp (analyticAt_segre_lift R Ψ' x0 j hu) 0).continuousAt.continuousWithinAt
    set O := Metric.ball u0 r ∩
      (fun u => Ψ' (segre (R.lift x0 ((R.A.chart j).symm u))) 0) ⁻¹' {0}ᶜ with hOdef
    have hO : IsOpen O :=
      (hcont0.mono hball).isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
    have hu1O : u1 ∈ O := by
      refine ⟨hu1B, ?_⟩
      obtain ⟨μ, hμ, hμeq⟩ := psi_lift_eq R (hball hu1B).2 Ψ'
      show Ψ' (segre (R.lift x0 x1)) 0 ≠ 0
      intro h
      apply h01
      rw [hμeq, Pi.smul_apply, smul_eq_mul, h, mul_zero]
    have himg : (brQ R Ψ' ∘ (R.A.chart j).symm) '' O ∈
        𝓝 ((brQ R Ψ' ∘ (R.A.chart j).symm) u1) := by
      rw [← he.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map (hO.mem_nhds hu1O)
    refine (Measure.measure_pos_of_mem_nhds (μ := volume) himg).ne' (measure_mono_null ?_ hnull)
    rintro _ ⟨u, huO, rfl⟩
    set x := (R.A.chart j).symm u
    have hxU : x ∈ R.U x0 := (hball huO.1).2
    obtain ⟨μ, hμ, hμeq⟩ := psi_lift_eq R hxU Ψ'
    have h0x : Ψ' (segre (R.lift x x)) 0 ≠ 0 := by
      rw [hμeq, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hμ huO.2
    obtain ⟨z2, hz2, hsz2, hΨz2⟩ := brW_mem_fibre R Ψ' hP'.1 hP'.2.1.2.1 h0x
    refine ⟨z2, hz2, ?_, ?_⟩
    · have hso : SameOrbit z2 (R.lift x x) :=
        sameOrbit_of_segre (R.mem x x (R.mem_U x)).1 _ (inv_ne_zero h0x) (by rw [hsz2]; rfl)
      refine mem_mcPts_of_sameOrbit hJf hso ⟨(R.mem x x (R.mem_U x)).1, fun g' hg' => ?_⟩
      obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.mp hg'
      rw [map_mul, eval_mul, (eval_lift_eq_zero_iff R hf hxU).mpr (hall u huO.1), mul_zero]
    · rw [hsz2, hΨz2]
      rfl
  · rintro w ⟨⟨-, hw0⟩, hwb⟩
    exact (eval_lift_eq_zero_iff R hf (hball hwb).2).mp hw0
end GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
