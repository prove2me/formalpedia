-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.isJacobiAlong_iff_chart
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:04:50.05917+00:00
-- url     : https://prove2.me/submissions/b9fa2547-8e7d-46fb-9a16-2c4a48b55599

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_22.hex_93.Thm_SingularityLab_Geometry_LorentzMetricC2_ChartMapC3_riem_pullback
import Theorems.hex_96.hex_f3.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_covDA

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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]











/-- `trD` is smooth along the chart (`y ↦ fderiv (transition e e') y` near `e x`). -/
private theorem differentiableAt_fderiv_transition {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    DifferentiableAt ℝ (fderiv ℝ (transition e e')) y :=
  ((transition_contDiffAt he he' hy).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
    (by simp)



























private theorem differentiableAt_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    DifferentiableAt ℝ (fun s => e (γ s)) t :=
  (hasDerivAt_chart hγ he ht).differentiableAt





/-- Representatives in two charts differ by the transition derivative. -/
private theorem rep_eventuallyEq {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source) :
    rep e' γ V =ᶠ[𝓝 t] fun s => trD e e' (γ s) (rep e γ V s) := by
  filter_upwards [eventually_mem_source hγ ht, eventually_mem_source hγ ht'] with s hs hs'
  simp only [rep]
  rw [← trD_comp (chart_mem_atlas E (γ s)) he he' (mem_chart_source E (γ s)) hs hs']
  rfl

/-- Differentiability of a representative transfers between charts. -/
private theorem differentiableAt_rep {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source)
    (hV : DifferentiableAt ℝ (rep e γ V) t) : DifferentiableAt ℝ (rep e' γ V) t := by
  have hD : DifferentiableAt ℝ (fun s => fderiv ℝ (transition e e') (e (γ s))) t :=
    (differentiableAt_fderiv_transition he he' (mem_transition_source ht ht')).comp t
      (differentiableAt_chart hγ he ht)
  exact (hD.clm_apply hV).congr_of_eventuallyEq (rep_eventuallyEq hγ.1 he he' ht ht')





namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



namespace LorentzMetricC2



/-- The Riemann tensor only depends on the metric near the point. -/
private theorem riem_eq_of_eqOn {M₁ M₂ : LorentzMetricC2 E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {x : E} (hx : x ∈ W) (u v w : E) :
    M₁.riem x u v w = M₂.riem x u v w := by
  have hΓ : EqOn M₁.Γ M₂.Γ W := fun y hy => Γ_eq_of_eqOn hW h hy
  have hd : fderiv ℝ M₁.Γ x = fderiv ℝ M₂.Γ x :=
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hW.mem_nhds hx) hΓ)
  simp only [riem, hd, hΓ hx]













end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)









/-- **Chart-change law for the Riemann tensor.** -/
private theorem riem_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) (u v w : E) :
    fderiv ℝ (transition e e') y ((S.metric e he).riem y u v w) =
      (S.metric e' he').riem (transition e e' y) (fderiv ℝ (transition e e') y u)
        (fderiv ℝ (transition e e') y v) (fderiv ℝ (transition e e') y w) := by
  rw [← LorentzMetricC2.riem_eq_of_eqOn (transition e e').open_source
    (S.transitionChart_pullback_g he he') hy]
  exact (S.transitionChart he he').riem_pullback hy u v w













































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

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

variable (S : LorentzSpacetimeC2 E X)









private theorem riem_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u v w : E) :
    trD e e' x ((S.metric e he).riem (e x) u v w) =
      (S.metric e' he').riem (e' x) (trD e e' x u) (trD e e' x v) (trD e e' x w) := by
  have h := S.riem_transition he he' (mem_transition_source hx hx') u v w
  rw [transition_apply_chart hx] at h
  exact h

/-- **Representative independence of the curvature.** -/
private theorem riemA_chart {γ : ℝ → X} {U V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    rep e γ (S.riemA γ U V W) t =
      (S.metric e he).riem (e (γ t)) (rep e γ U t) (rep e γ V t) (rep e γ W t) :=
  S.riem_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (U t) (V t) (W t)

























































/-- On an open set mapped into a chart, the chart representative of `D_t J` is the chart covariant
derivative of the representative of `J` (germ form). -/
private theorem rep_covDA_eventuallyEq {γ : ℝ → X} {I K : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hKe : ∀ s ∈ K, γ s ∈ e.source) {J : ℝ → E} (hJ : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s)
    {t : ℝ} (ht : t ∈ K) :
    rep e γ (S.covDA γ J) =ᶠ[𝓝 t] (S.metric e he).covD (fun s => e (γ s)) (rep e γ J) :=
  Filter.mem_of_superset (hK.mem_nhds ht) fun s hs =>
    S.rep_covDA (hγ.curveDiffAt S (hKI hs))
      (differentiableAt_rep (hγ.curveDiffAt S (hKI hs)) he (chart_mem_atlas E (γ s)) (hKe s hs)
        (mem_chart_source E (γ s)) (hJ s hs)) he (hKe s hs)

/-- **Chart dictionary for Jacobi fields**: on an open subinterval mapped into a chart `e`, the
intrinsic Jacobi equation holds iff the chart representative is a chart Jacobi field. -/
private theorem __p2m_sourceProof_1da55b87b77e1560 {γ : ℝ → X} {I K : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hKe : ∀ s ∈ K, γ s ∈ e.source) {J : ℝ → E} :
    S.IsJacobiAlong γ J K ↔ (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) K := by
  have hd : ∀ s ∈ K, CurveDiffAt (E := E) γ s := fun s hs => hγ.curveDiffAt S (hKI hs)
  have hcs : ∀ s ∈ K, chartAt E (γ s) ∈ atlas E X := fun s _ => chart_mem_atlas E (γ s)
  have hms : ∀ s ∈ K, γ s ∈ (chartAt E (γ s)).source := fun s _ => mem_chart_source E (γ s)
  constructor
  · intro hJ t ht
    have hJe : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s := fun s hs =>
      differentiableAt_rep (hd s hs) (hcs s hs) he (hms s hs) (hKe s hs) (hJ s hs).1.1
    have hev := S.rep_covDA_eventuallyEq hγ hK hKI he hKe hJe ht
    have hPe : DifferentiableAt ℝ (rep e γ (S.covDA γ J)) t :=
      differentiableAt_rep (hd t ht) (hcs t ht) he (hms t ht) (hKe t ht) (hJ t ht).1.2
    refine ⟨hJe t ht, hPe.congr_of_eventuallyEq hev.symm, ?_⟩
    rw [← LorentzMetricC2.covD_congr hev,
      ← S.rep_covDA (hd t ht) (hJ t ht).1.2 he (hKe t ht),
      deriv_chart (hd t ht) he (hKe t ht), ← S.riemA_chart he (hKe t ht)]
    simp only [rep, ← map_add, (hJ t ht).2, map_zero]
  · intro hJ t ht
    have hJe : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s := fun s hs => (hJ s hs).1
    have hev := S.rep_covDA_eventuallyEq hγ hK hKI he hKe hJe ht
    have hPe : DifferentiableAt ℝ (rep e γ (S.covDA γ J)) t :=
      (hJ t ht).2.1.congr_of_eventuallyEq hev
    have hPc := differentiableAt_rep (hd t ht) he (hcs t ht) (hKe t ht) (hms t ht) hPe
    refine ⟨⟨differentiableAt_rep (hd t ht) he (hcs t ht) (hKe t ht) (hms t ht) (hJe t ht),
      hPc⟩, ?_⟩
    have h3 := (hJ t ht).2.2
    rw [← LorentzMetricC2.covD_congr hev,
      ← S.rep_covDA (hd t ht) hPc he (hKe t ht),
      deriv_chart (hd t ht) he (hKe t ht), ← S.riemA_chart he (hKe t ht)] at h3
    simp only [rep, ← map_add] at h3
    exact trD_injective (hcs t ht) he (hms t ht) (hKe t ht) (h3.trans (map_zero _).symm)













end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_1da55b87b77e1560) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_1da55b87b77e1560
