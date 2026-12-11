-- Prove2me | solution 1 for SingularityLab.Geometry.conjugateLonger
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:30:10.562033+00:00
-- url     : https://prove2.me/submissions/0eed8149-130a-4f4d-8a2c-399e0ee169ef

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
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_72.hex_e5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_exists_parallelAlong
import Theorems.hex_fd.hex_92.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isSpacetimeGeodesic_const
import Theorems.hex_4f.hex_b8.Thm_SingularityLab_Geometry_brokenJacobiIndex
import Theorems.hex_dd.hex_f3.Thm_SingularityLab_Geometry_timelikeSplice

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

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A chart geodesic on its open parameter set is `C¹` there. -/
private theorem LorentzMetricC2.IsGeodesic.contDiffOn {M : LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ}
    (h : M.IsGeodesic c K) : ContDiffOn ℝ 1 c K := by
  have hd : DifferentiableOn ℝ c K := fun t ht =>
    (h.hasDerivAt t ht).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (deriv c) K := fun t ht =>
    (h.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt
  have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := c) (n := 0) h.isOpen).2
    ⟨hd, by simp, contDiffOn_zero.2 hc⟩
  simpa using this

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)












/-- **Zero initial velocity**: the radial curve is constant for every `s`. -/
private theorem radialVar_of_zero {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (h : V t = 0) (s : ℝ) :
    S.radialVar γ V s t = γ t ∧ s ∈ S.radialDom γ V t := by
  obtain ⟨-, -, -, -, huniq⟩ := S.maxGeo_spec (γ t) (V t) 0
  have hvel : vel (E := E) (fun _ : ℝ => γ t) 0 = V t := by
    rw [h]; simp only [vel]; exact deriv_const _ _
  obtain ⟨hsub, heq⟩ := huniq (fun _ => γ t) univ (S.isSpacetimeGeodesic_const (γ t))
    (mem_univ _) rfl hvel
  exact ⟨(heq (mem_univ s)).symm, hsub (mem_univ s)⟩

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

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

/-- An open interval around `t ∈ I` inside `I`, mapped into the preferred chart at `γ t`. -/
private theorem exists_chart_interval (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) :
    ∃ ρ > (0 : ℝ), Ioo (t - ρ) (t + ρ) ⊆ I ∧
      ∀ s ∈ Ioo (t - ρ) (t + ρ), γ s ∈ (chartAt E (γ t)).source := by
  have h1 : I ∈ 𝓝 t := hγ.1.mem_nhds ht
  have h2 : γ ⁻¹' (chartAt E (γ t)).source ∈ 𝓝 t :=
    (hγ.continuousAt S ht).preimage_mem_nhds
      ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  refine ⟨ρ, hρ, fun s hs => (hball ?_).1, fun s hs => (hball ?_).2⟩ <;>
    rwa [Real.ball_eq_Ioo]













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

private theorem rep_fsmul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (f : ℝ → ℝ) (V : ℝ → E) :
    rep e γ (fun t => f t • V t) = fun t => f t • rep e γ V t :=
  funext fun s => by simp only [rep, map_smul]

private theorem rep_add_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (ε : ℝ) :
    rep e γ (fun t => V t + ε • W t) = fun t => rep e γ V t + ε • rep e γ W t :=
  funext fun s => by simp only [rep, map_add, map_smul]

private theorem c1Along_fsmul {γ : ℝ → X} {I : Set ℝ} {f : ℝ → ℝ} {V : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hV : C1Along γ V I) : C1Along γ (fun t => f t • V t) I := fun t ht => by
  rw [rep_fsmul]
  exact hf.contDiffAt.smul (hV t ht)

private theorem c1Along_add_smul {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : C1Along γ V I)
    (hW : C1Along γ W I) (ε : ℝ) : C1Along γ (fun t => V t + ε • W t) I := fun t ht => by
  rw [rep_add_smul]
  exact (hV t ht).add ((hW t ht).const_smul ε)

private theorem c1Along_smul {γ : ℝ → X} {I : Set ℝ} {W : ℝ → E} (hW : C1Along γ W I) (ε : ℝ) :
    C1Along γ (fun t => ε • W t) I := c1Along_fsmul contDiff_const hW





namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}



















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

private theorem rep_zero_field (e : OpenPartialHomeomorph X E) (γ : ℝ → X) :
    rep e γ (fun _ => (0 : E)) = fun _ => 0 :=
  funext fun s => by simp only [rep, map_zero]

private theorem c1Along_zero_field {γ : ℝ → X} {I : Set ℝ} : C1Along γ (fun _ => (0 : E)) I :=
  fun t _ => by rw [rep_zero_field]; exact contDiffAt_const

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

private theorem covDA_zero_field {t : ℝ} : S.covDA γ (fun _ => (0 : E)) t = 0 := by
  simp only [covDA, LorentzMetricC2.covD, rep_zero_field, deriv_const, map_zero, add_zero]

private theorem indexDensity_zero_field {t : ℝ} : S.indexDensity γ (fun _ => (0 : E)) t = 0 := by
  have hR : S.riemA γ (fun _ => (0 : E)) (vel γ) (vel γ) t = 0 := by
    show (S.met (γ t)).riemOp _ _ _ 0 = 0
    exact map_zero _
  simp only [indexDensity, gA, S.covDA_zero_field, hR, map_zero, sub_zero]

private theorem indexForm_zero_field (a b : ℝ) : S.indexForm γ (fun _ => (0 : E)) a b = 0 := by
  show (∫ t in a..b, S.indexDensity γ (fun _ => (0 : E)) t) = 0
  simp only [S.indexDensity_zero_field, intervalIntegral.integral_zero]

private theorem radialSlice_zero_field (s : ℝ) : S.radialSlice γ (fun _ => (0 : E)) s = γ :=
  funext fun _ => (S.radialVar_of_zero (γ := γ) (V := fun _ => (0 : E)) rfl s).1

/-- The unit future-timelike geodesic itself is an actual `C¹` future-timelike curve on any
closed subsegment (degenerate segments included). -/
private theorem futureTimelike_geodesic (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (habI : Icc a b ⊆ I)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) : S.IsFutureTimelikeC1On γ a b := by
  intro t ht
  have htI := habI ht
  obtain ⟨ρ, hρ, hKI, hKc⟩ := S.exists_chart_interval hγ htI
  have htK : t ∈ Ioo (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
  have hgeo := LorentzSpacetimeC2.IsSpacetimeGeodesic.chart S hγ (chart_mem_atlas E (γ t))
    isOpen_Ioo isPreconnected_Ioo ⟨t, htK⟩ hKI hKc
  refine ⟨hγ.continuousAt S htI, hgeo.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htK), ?_,
    hfut t ht⟩
  rw [hunit t ht]
  norm_num

private theorem properTimeC2_geodesic {a b : ℝ} (hab : a ≤ b)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1) : S.properTimeC2 γ a b = b - a := by
  show (∫ t in a..b, Real.sqrt (-(S.gA γ (vel γ) (vel γ) t))) = b - a
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
    simp only
    rw [hunit t (by rwa [uIcc_of_le hab] at ht), neg_neg, Real.sqrt_one]]
  simp

end LorentzSpacetimeC2

open LorentzSpacetimeC2 in
/-- **SG-24 main root** (`ConjugateLonger`). -/
private theorem __p2m_sourceProof_dc0e996e74722f8b : SG24Spec.ConjugateLonger (E := E) (X := X) := by
  intro S γ I a b t₀ t₁ hγ habI hat₀ ht₁b hconj hunit hfut
  obtain ⟨-, ht₀I, ht₁I, h01, J, hJ, hJ0, hP0, hJ1⟩ := hconj
  have hab : a ≤ b := by linarith
  have hbI : b ∈ I := habI ⟨hab, le_rfl⟩
  have ht₁ab : t₁ ∈ Icc a b := ⟨by linarith, ht₁b.le⟩
  obtain ⟨P, hP, hPt⟩ := S.exists_parallelAlong hγ ht₁I (-S.covDA γ J t₁)
  have hT : S.gA γ (vel γ) (vel γ) t₁ < 0 := by rw [hunit t₁ ht₁ab]; norm_num
  obtain ⟨hα, hεpos, hJC, hPC, hWC, horthJW, hW0, hWb, hW1, hIJ, hB, hquad⟩ :=
    brokenJacobiIndex S γ I t₀ t₁ b J P hγ ht₀I hbI h01 ht₁b hJ hJ0 hP0 hJ1 hT hP hPt
  set W := conjCorrector P t₀ t₁ b with hW_def
  set α := S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ with hα_def
  set β := S.indexForm γ W t₀ t₁ + S.indexForm γ W t₁ b with hβ_def
  set ε := conjEps α β with hε_def
  obtain ⟨hsum, hnegf⟩ := hquad ε
  have hneg := hnegf rfl
  set V₁ : ℝ → E := fun t => J t + ε • W t with hV₁_def
  set V₂ : ℝ → E := fun t => ε • W t with hV₂_def
  have hV₁C : C1Along γ V₁ I := c1Along_add_smul hJC hWC ε
  have hV₂C : C1Along γ V₂ I := c1Along_smul hWC ε
  have hsubt : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left hat₀
  have hsub0 : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
  have horth₁ : ∀ t ∈ Icc t₀ t₁, S.gA γ V₁ (vel γ) t = 0 := fun t ht => by
    have htI : t ∈ I := habI (hsubt ⟨ht.1, ht.2.trans ht₁b.le⟩)
    show (S.met (γ t)).g _ (J t + ε • W t) (vel γ t) = 0
    rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have h1 := (horthJW t htI).1
    have h2 := (horthJW t htI).2
    simp only [gA] at h1 h2
    rw [h1, h2]; ring
  have horth₂ : ∀ t ∈ Icc t₁ b, S.gA γ V₂ (vel γ) t = 0 := fun t ht => by
    have htI : t ∈ I := habI (hsubt ⟨h01.le.trans ht.1, ht.2⟩)
    show (S.met (γ t)).g _ (ε • W t) (vel γ t) = 0
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    have h2 := (horthJW t htI).2
    simp only [gA] at h2
    rw [h2]; ring
  have horth₀ : ∀ t ∈ Icc a t₀, S.gA γ (fun _ => (0 : E)) (vel γ) t = 0 := fun t _ => by
    show (S.met (γ t)).g _ 0 (vel γ t) = 0
    rw [map_zero, _root_.zero_apply]
  have hV₁t₀ : V₁ t₀ = 0 := by simp [hV₁_def, hJ0, hW0]
  have hV₁₂ : V₁ t₁ = V₂ t₁ := by simp [hV₁_def, hV₂_def, hJ1]
  have hV₂b : V₂ b = 0 := by simp [hV₂_def, hWb]
  obtain ⟨hpts, δ, ⟨hδ, hT12, hval12, Λ₁, hΛd, hΛ0, hΛdd⟩, hlong⟩ :=
    timelikeSplice S γ I V₁ V₂ t₀ t₁ b hγ h01 ht₁b (hsubt.trans habI) hV₁C hV₂C
      (fun t ht => hunit t (hsubt ht)) (fun t ht => hfut t (hsubt ht)) horth₁ horth₂ hV₁t₀ hV₁₂
      hV₂b
  have hI12 : S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b = -2 * ε * α + ε ^ 2 * β := hsum
  have hI0 := S.indexForm_zero_field (γ := γ) a t₀
  have hL0 : ∀ σ : ℝ, S.properTimeC2 (S.radialSlice γ (fun _ => (0 : E)) σ) a t₀ = t₀ - a :=
    fun σ => by
      rw [S.radialSlice_zero_field σ]
      exact S.properTimeC2_geodesic hat₀ fun t ht => hunit t (hsub0 ht)
  have hT0 : ∀ σ : ℝ, S.IsFutureTimelikeC1On (S.radialSlice γ (fun _ => (0 : E)) σ) a t₀ :=
    fun σ => by
      rw [S.radialSlice_zero_field σ]
      exact S.futureTimelike_geodesic hγ (hsub0.trans habI) (fun t ht => hunit t (hsub0 ht))
        (fun t ht => hfut t (hsub0 ht))
  have hsumneg : S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b < 0 := by rw [hI12]; exact hneg
  obtain ⟨ε', hε', hlt⟩ := hlong hsumneg
  refine ⟨fun _ => 0, V₁, V₂, c1Along_zero_field, hV₁C, hV₂C, horth₀, horth₁, horth₂, rfl,
    hV₁t₀.symm, hV₁₂, hV₂b, by rw [hI0, zero_add]; exact hsumneg, fun s => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpts s
    exact ⟨(S.radialVar_of_zero (γ := γ) (V := fun _ => (0 : E)) rfl s).1,
      by rw [(S.radialVar_of_zero (γ := γ) (V := fun _ => (0 : E)) rfl s).1, h1], h2, h3⟩
  · refine ⟨δ, hδ, Λ₁, fun s hs => ?_, ?_, hΛ0, ?_⟩
    · have h := (hasDerivAt_const s (t₀ - a)).fun_add (hΛd s hs)
      simp only [zero_add] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
      simp only [hL0, add_assoc]
    · rw [hL0, add_assoc, hval12]; ring
    · rw [hI0, zero_add]; exact hΛdd
  · refine ⟨ε', hε', fun s hs0 hsε => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hlt s hs0 hsε
    refine ⟨hT0 s, h1, h2, ?_⟩
    rw [hL0, add_assoc]
    linarith

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_dc0e996e74722f8b) := @SingularityLab.Geometry.__p2m_sourceProof_dc0e996e74722f8b
