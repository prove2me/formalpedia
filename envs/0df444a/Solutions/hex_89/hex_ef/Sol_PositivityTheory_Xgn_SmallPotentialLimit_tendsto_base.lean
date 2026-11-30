-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.tendsto_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:48:25.226341+00:00
-- url     : https://prove2.me/submissions/9d3f8162-e4bd-47de-b3db-95768b4a1671

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_4e.hex_92.Thm_PositivityTheory_Xgn_SmallPotentialLimit_one_le_log
import Theorems.hex_a0.hex_53.Thm_PositivityTheory_Xgn_SmallPotentialLimit_defect_bound
import Theorems.hex_80.hex_76.Thm_PositivityTheory_Xgn_SmallPotentialLimit_defect_cont
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {σ : Type} (S : AnSys e σ)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution (hC : ConvergenceSignedStatement) (a : σ) (w : Fin e → σ) :
    Tendsto (fun t => mInt S.A (fun i => S.potT (w i) t) (fun y => S.ph a y - S.phT a t y))
      (𝓝[>] 0) (𝓝 0) := by
  classical
  letI : MeasurableSpace S.X := borel S.X
  haveI : BorelSpace S.X := ⟨rfl⟩
  have hcl : IsClosed (bdry S.s) := LeviFormBoundaryTopology.isClosed_bdry S.sec
  have ht0 : 0 < S.t₀ := (S.reg a).1
  have hlim := hC S.A S.Θ S.L S.s S.m S.W S.potΘ S.posΘ S.potL S.sec S.snc S.norm_le
    (fun i => S.th (w i)) (fun i => S.ph (w i)) (fun i => S.phT (w i)) S.C₅ S.C S.t₀
    (fun i => S.sing (w i)) (fun i => S.reg (w i)) (fun i => S.c2 (w i))
    (fun _ => 0) (fun t y => if 0 < t ∧ t ≤ S.t₀ then S.ph a y - S.phT a t y else 0) (|S.C| + |S.C₅|)
    (fun t => by
      by_cases h : 0 < t ∧ t ≤ S.t₀
      · simp only [if_pos h]
        exact defect_cont S a h.1 h.2
      · simp only [if_neg h]
        exact continuousOn_const)
    (fun t y hy => by
      by_cases h : 0 < t ∧ t ≤ S.t₀
      · simp only [if_pos h]
        exact defect_bound S a h.1 h.2 hy
      · simp only [if_neg h, abs_zero]
        exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_log S y)))
    (by
      refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx => ?_
      obtain ⟨j, hj⟩ := S.A.cover x
      have hO : IsOpen ((S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' (bdry S.s)ᶜ) :=
        (S.A.chart j).isOpen_inter_preimage_symm hcl.isOpen_compl
      have hm : S.A.chart j x ∈ (S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' (bdry S.s)ᶜ :=
        ⟨(S.A.chart j).map_source hj, by
          show (S.A.chart j).symm (S.A.chart j x) ∈ (bdry S.s)ᶜ
          rw [(S.A.chart j).left_inv hj]
          exact hx⟩
      obtain ⟨Kc, hKc, hxK, hK⟩ := exists_compact_subset hO hm
      have hu := Metric.tendstoUniformlyOn_iff.1 (S.c2 a j Kc hK hKc).1 ε hε
      refine ⟨(S.A.chart j).source ∩ S.A.chart j ⁻¹' Kc, mem_nhdsWithin_of_mem_nhds
        (inter_mem ((S.A.chart j).open_source.mem_nhds hj)
          (((S.A.chart j).continuousAt hj).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hxK))), ?_⟩
      filter_upwards [hu, Ioc_mem_nhdsGT ht0] with t ht ht' y hy
      have h1 := ht _ hy.2
      simp only [Function.comp_apply, (S.A.chart j).left_inv hy.1] at h1
      rw [if_pos ⟨ht'.1, ht'.2⟩, Real.dist_eq, zero_sub, abs_neg]
      rwa [Real.dist_eq] at h1)
  have h0 : mInt S.A (fun i => S.th (w i) + LocPot.ofFun (S.ph (w i))) (fun _ => (0 : ℝ)) = 0 := by
    unfold mInt
    split_ifs
    · simp [integralWith]
    · rfl
  have h2 := hlim.2
  rw [h0] at h2
  refine h2.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht0] with t ht
  simp only [if_pos (show 0 < t ∧ t ≤ S.t₀ from ⟨ht.1, ht.2⟩)]
  rfl
end PositivityTheory.Xgn.SmallPotentialLimit
