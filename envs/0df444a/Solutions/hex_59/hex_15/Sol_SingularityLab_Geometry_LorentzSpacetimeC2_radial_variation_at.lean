-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.radial_variation_at
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:21:07.755168+00:00
-- url     : https://prove2.me/submissions/0dd73a36-8862-4a43-a76a-13a4e943cf75

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_f8.hex_0b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_variation
import Theorems.hex_05.hex_87.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_contDiffAt_radialZeta

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}







private theorem vel_congr_curve {γ γ' : ℝ → X} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    vel (E := E) γ t = vel γ' t := by
  have h0 : γ t = γ' t := h.self_of_nhds
  simp only [vel, h0]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [h] with s hs; rw [hs]











variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₀ ε : ℝ} {V : Set (E × E)}
  {Φ : ℝ × (E × E) → E × E}













end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The SG-22 family in chart `e` at the initial phase `radialZeta e γ V t` is the radial curve. -/
private theorem famC_radialZeta {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X}
    {V : ℝ → E} {t : ℝ} (ht : γ t ∈ e.source) :
    S.famC e 0 (radialZeta e γ V t) = S.radialCurve γ V t ∧
      S.domC e 0 (radialZeta e γ V t) = S.radialDom γ V t := by
  have hx : e.symm (e (γ t)) = γ t := e.left_inv ht
  have hv : trD e (chartAt E (γ t)) (γ t) (rep e γ V t) = V t :=
    trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)
  refine ⟨?_, ?_⟩
  · funext s
    simp only [famC, radialZeta, radialCurve, radialVar]
    rw [hx, hv]
  · simp only [domC, radialZeta, radialDom]
    rw [hx, hv]












end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translation of the parameter does not change the derivative. -/
private theorem hasDerivAt_of_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {D : F} {t : ℝ} (h : HasDerivAt (fun r => g (t + r)) D 0) : HasDerivAt g D t := by
  have h' : HasDerivAt (fun r => g (t + r)) D (-t + t) := by rwa [neg_add_cancel]
  have h2 := h'.comp_const_add (-t) t
  convert h2 using 1
  funext x
  simp

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Velocity is invariant under parameter translation. -/
private theorem vel_comp_const_add (c : ℝ → X) (t : ℝ) :
    vel (E := E) (fun r => c (t + r)) 0 = vel c t := by
  have h := deriv_comp_const_add (f := fun s => chartAt E (c t) (c s)) (a := t) (x := (0 : ℝ))
  simp only [add_zero] at h
  simp only [vel, add_zero]
  exact h

/-- Phase readings depend only on the curve. -/
private theorem phaseRead_congr_fun {P P' : Type*} (e' : OpenPartialHomeomorph X E) {C : P → ℝ → X}
    {C' : P' → ℝ → X} {q : P} {q' : P'} (h : C q = C' q') (t : ℝ) :
    phaseRead e' C q t = phaseRead e' C' q' t := by
  simp only [phaseRead, h]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)



variable {S}



section Box

variable {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem eventually_famC_eq (hγ : S.IsSpacetimeGeodesic γ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {t : ℝ} (htI : t ∈ I) (hte : γ t ∈ e.source) :
    ∀ᶠ t' in 𝓝 t, γ t' ∈ e.source ∧
      S.famC e 0 (radialZeta e γ V t') = S.radialCurve γ V t' := by
  filter_upwards [eventually_mem_source (hγ.continuousAt S htI) hte] with t' ht'
  exact ⟨ht', (S.famC_radialZeta (V := V) he ht').1⟩



/-- **The actual `U`-variation at a box point**: `U_t = ∂ₜF` is Jacobi at `s` along `α_t`, and the
chart readings of `U` and `D_sU` are the actual `t`-derivative of the chart phase reading. -/
private theorem __p2m_sourceProof_7af325044520e15d (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {s t : ℝ} (hs : s ∈ Ioo (-η) η)
    (ht : t ∈ Ioo L R) {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hsrc : S.radialVar γ V s t ∈ e'.source) :
    S.JacobiAt (S.radialCurve γ V t) (S.radialU γ V t) s ∧
    HasDerivAt (fun t' => phaseRead e' (S.radialCurve γ V) t' s)
      (rep e' (S.radialCurve γ V t) (S.radialU γ V t) s,
        rep e' (S.radialCurve γ V t) (S.radialP γ V t) s -
          (S.metric e' he').Γ (phaseRead e' (S.radialCurve γ V) t s).1
            (phaseRead e' (S.radialCurve γ V) t s).2
            (rep e' (S.radialCurve γ V t) (S.radialU γ V t) s)) t := by
  obtain ⟨e, he, hte, hL⟩ := hbox s hs t (Ioo_subset_Icc_self ht)
  have htI := hLR (Ioo_subset_Icc_self ht)
  have hζ := S.contDiffAt_radialZeta hγ hV he htI hte
  have hev_cd : ∀ᶠ t' in 𝓝 t, ContDiffAt ℝ 1 (radialZeta e γ V) t' :=
    hζ.eventually (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_famC_eq (V := V) hγ he htI hte).and hev_cd)
  set zc : ℝ → E × E := fun r => radialZeta e γ V (t + r) with hzc_def
  have hdist : ∀ r ∈ Ioo (-δ) δ, dist (t + r) t < δ := fun r hr => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_lt]; exact ⟨hr.1, hr.2⟩
  have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := fun r hr =>
    ((hball (hdist r hr)).2.comp r (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  have hzc0 : zc 0 = radialZeta e γ V t := by simp [zc]
  have hcurve := (S.famC_radialZeta (V := V) he hte).1
  have hsrc' : S.famC e 0 (radialZeta e γ V t) s ∈ e'.source := by rw [hcurve]; exact hsrc
  obtain ⟨hJ, hD, hrepU, hrepP⟩ := hL.variation he' hsrc' hδ hzcC hzc0
  have hev0 : ∀ᶠ r in 𝓝 (0 : ℝ), γ (t + r) ∈ e.source ∧
      S.famC e 0 (radialZeta e γ V (t + r)) = S.radialCurve γ V (t + r) := by
    have hlim : Filter.Tendsto (fun r : ℝ => t + r) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun r : ℝ => t + r)
    exact hlim.eventually (eventually_famC_eq (V := V) hγ he htI hte)
  have hvar : (varField fun r => S.famC e 0 (zc r)) = S.radialU γ V t := by
    funext s'
    simp only [varField, radialU]
    rw [← vel_comp_const_add (S.radialSlice γ V s') t]
    apply vel_congr_curve
    filter_upwards [hev0] with r hr
    show S.famC e 0 (radialZeta e γ V (t + r)) s' = S.radialSlice γ V s' (t + r)
    rw [hr.2]; rfl
  rw [hcurve, hvar] at hJ hrepU
  rw [hvar] at hrepP
  rw [phaseRead_congr_fun e' hcurve s] at hrepP
  rw [hcurve] at hrepP
  refine ⟨hJ, ?_⟩
  have hD' : HasDerivAt (fun r => phaseRead e' (S.radialCurve γ V) (t + r) s)
      (fderiv ℝ (fun q => phaseRead e' (S.famC e 0) q s) (radialZeta e γ V t) (deriv zc 0)) 0 := by
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hev0] with r hr
    exact phaseRead_congr_fun e' hr.2.symm s
  have hD'' := hasDerivAt_of_shift (g := fun t' => phaseRead e' (S.radialCurve γ V) t' s) (t := t) hD'

  have hval : ((rep e' (S.radialCurve γ V t) (S.radialU γ V t) s,
      rep e' (S.radialCurve γ V t) (S.radialP γ V t) s -
        (S.metric e' he').Γ (phaseRead e' (S.radialCurve γ V) t s).1
          (phaseRead e' (S.radialCurve γ V) t s).2
          (rep e' (S.radialCurve γ V t) (S.radialU γ V t) s)) : E × E) =
      fderiv ℝ (fun q => phaseRead e' (S.famC e 0) q s) (radialZeta e γ V t) (deriv zc 0) := by
    refine Prod.ext hrepU ?_
    simp only [radialP]
    rw [hrepP, hrepU, add_sub_cancel_right]
  rw [hval]
  exact hD''



end Box

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_7af325044520e15d) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_7af325044520e15d
