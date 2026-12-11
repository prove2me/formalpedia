-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.aux_readings
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:22:27.007692+00:00
-- url     : https://prove2.me/submissions/7f92827d-ddd8-46a3-92fb-14215bbb89d9

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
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
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_f2.hex_f6.Def_SingularityLab_C2ProofContext_Geometry_SG25Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_92.hex_c1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_continuousAt
import Theorems.hex_be.hex_8e.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_aux_read
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.hex_59.hex_15.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_variation_at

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
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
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
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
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
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}













variable [FiniteDimensional ℝ E]



















private theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)

private theorem continuousAt_Γ (hx : x ∈ M.U) : ContinuousAt M.Γ x :=
  (M.differentiableAt_Γ hx).continuousAt





end LorentzMetricC2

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

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)























/-- **Actual velocity in any chart**: `(e ∘ γ)'(t) = D(transition)(vel γ t)`. -/
private theorem IsSpacetimeGeodesic.hasDerivAt_chart {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    HasDerivAt (fun s => e (γ s))
      (fderiv ℝ (transition (chartAt E (γ t)) e) (chartAt E (γ t) (γ t)) (vel γ t)) t :=
  SingularityLab.Geometry.hasDerivAt_chart (h.curveDiffAt S ht) he hte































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

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The actual velocity from the derivative of the reading in any atlas chart. -/
private theorem vel_eq_trD_deriv {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    vel (E := E) γ t = trD e (chartAt E (γ t)) (γ t) (deriv (fun s => e (γ s)) t) := by
  rw [(hγ.hasDerivAt_chart S ht he hte).deriv]
  exact (trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) hte (vel γ t)).symm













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



variable {S}

/-- The chart reading of the `s`-velocity of a radial curve is its chart derivative. -/
private theorem rep_radialW {γ : ℝ → X} {V : ℝ → E} {t s : ℝ}
    (hg : S.IsSpacetimeGeodesic (S.radialCurve γ V t) (S.radialDom γ V t))
    (hs : s ∈ S.radialDom γ V t) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hse : S.radialVar γ V s t ∈ e.source) :
    rep e (S.radialCurve γ V t) (S.radialW γ V t) s =
      deriv (fun τ => e (S.radialCurve γ V t τ)) s := by
  have h := S.vel_eq_trD_deriv hg hs he hse
  simp only [rep, radialW]
  rw [h]
  exact trD_inv he (chart_mem_atlas E _) hse (mem_chart_source E _) _

section Box

variable {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}









end Box

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



private theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]



private theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)







namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}



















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

section Generic

variable {Q : Type*} [TopologicalSpace Q]





end Generic

section Aux

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E}





private theorem c1Along_auxField (hV : C1Along γ V I) (hZ : C1Along γ Z I) (u : ℝ) :
    C1Along γ (auxField V Z u) I :=
  c1Along_add_smul hV hZ u






end Aux

end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

section Box3

variable {S} {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E} {η L R : ℝ}





/-- Joint continuity of the `U`, `P = D_rU`, `W` readings of `G` in `(r,u,t)`. -/
private theorem __p2m_sourceProof_6d4d0beb68e549ed (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    (hZ : C1Along γ Z I) (hη : 0 < η) (hLR : Icc L R ⊆ I)
    (hbox : ∀ u ∈ Ioo (-η) η, S.RadialBox γ (auxField V Z u) η L R)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R))
    (hsrc : S.auxVar γ V Z p.1 p.2.1 p.2.2 ∈ e'.source) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialP γ (auxField V Z q.2.1) q.2.2) q.1) p ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
      (S.radialW γ (auxField V Z q.2.1) q.2.2) q.1) p := by
  set Θ : ℝ × ℝ × ℝ → E × E := fun q =>
    phaseRead e' (fun w : ℝ × ℝ => S.radialCurve γ (auxField V Z w.1) w.2) q.2 q.1 with hΘ_def
  have hΘ : ContDiffAt ℝ 1 Θ p := S.aux_read hγ hV hZ hLR hbox he' hp hsrc
  have hbo : IsOpen (Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hFc := S.aux_continuousAt hγ hV hZ hLR hbox hp
  have hb1 : ∀ᶠ q in 𝓝 p, q ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) := hbo.mem_nhds hp
  have hb2 : ∀ᶠ q in 𝓝 p, S.auxVar γ V Z q.1 q.2.1 q.2.2 ∈ e'.source :=
    hFc.preimage_mem_nhds (e'.open_source.mem_nhds hsrc)
  have hN : ∀ᶠ q in 𝓝 p, q ∈ Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) ∧
      S.auxVar γ V Z q.1 q.2.1 q.2.2 ∈ e'.source ∧ ContDiffAt ℝ 1 Θ q :=
    hb1.and (hb2.and (hΘ.eventually (by simp)))
  have hid : ∀ᶠ q in 𝓝 p,
      ((rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
          (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1,
        rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
            (S.radialP γ (auxField V Z q.2.1) q.2.2) q.1 -
          (S.metric e' he').Γ (Θ q).1 (Θ q).2
            (rep e' (S.radialCurve γ (auxField V Z q.2.1) q.2.2)
              (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1)) : E × E) =
        fderiv ℝ Θ q (0, (0, 1)) := by
    filter_upwards [hN] with q hq
    obtain ⟨hqb, hqs, hqd⟩ := hq
    have h1 := (S.radial_variation_at hγ (c1Along_auxField hV hZ q.2.1) hLR
      (hbox q.2.1 hqb.2.1) hqb.1 hqb.2.2 he' hqs).2
    have h2 : HasDerivAt (fun t' => Θ (q.1, (q.2.1, t'))) (fderiv ℝ Θ q (0, (0, 1))) q.2.2 := by
      have hl : HasDerivAt (fun t' : ℝ => ((q.1, (q.2.1, t')) : ℝ × ℝ × ℝ))
          ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) q.2.2 :=
        (hasDerivAt_const q.2.2 q.1).prodMk
          ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
      exact (hqd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2.2 hl
    exact h1.unique h2
  have hfd : ContinuousAt (fun q => fderiv ℝ Θ q (0, (0, 1))) p :=
    ((hΘ.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hΘc : ContinuousAt Θ p := hΘ.continuousAt
  have hmem : (Θ p).1 ∈ (S.metric e' he').U := S.metric_mem_U he' hsrc
  have hΓc : ContinuousAt (fun q => (S.metric e' he').Γ (Θ q).1) p :=
    ContinuousAt.comp (g := (S.metric e' he').Γ) (f := fun q => (Θ q).1)
      ((S.metric e' he').continuousAt_Γ hmem) hΘc.fst
  have hU : ContinuousAt (fun q : ℝ × ℝ × ℝ => rep e'
      (S.radialCurve γ (auxField V Z q.2.1) q.2.2) (S.radialU γ (auxField V Z q.2.1) q.2.2) q.1)
      p :=
    hfd.fst.congr (hid.mono fun q hq => (congrArg Prod.fst hq).symm)
  refine ⟨hU, ?_, ?_⟩
  · have hc : ContinuousAt (fun q => (fderiv ℝ Θ q (0, (0, 1))).2 +
        (S.metric e' he').Γ (Θ q).1 (Θ q).2 (fderiv ℝ Θ q (0, (0, 1))).1) p :=
      hfd.snd.add ((hΓc.clm_apply hΘc.snd).clm_apply hfd.fst)
    refine hc.congr (hid.mono fun q hq => ?_)
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only at h1 h2
    dsimp only
    rw [← h2, ← h1]; abel
  · have hc : ContinuousAt (fun q => (Θ q).2) p := hΘc.snd
    refine hc.congr ?_
    filter_upwards [hN] with q hq
    obtain ⟨hqb, hqs, -⟩ := hq
    have h1 := (S.radialFamilyProps hγ (c1Along_auxField hV hZ q.2.1) hη hLR
      (hbox q.2.1 hqb.2.1)).1 q.2.2 hqb.2.2
    exact (rep_radialW h1.2.1 (h1.1 hqb.1) he' hqs).symm







end Box3



end LorentzSpacetimeC2

end SingularityLab.Geometry


end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_6d4d0beb68e549ed) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_6d4d0beb68e549ed
