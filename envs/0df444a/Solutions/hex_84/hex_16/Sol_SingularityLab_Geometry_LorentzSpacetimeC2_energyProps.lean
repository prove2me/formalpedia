-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.energyProps
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:25:38.188101+00:00
-- url     : https://prove2.me/submissions/b3ab9028-4800-4c97-afa6-02d87afb54b8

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
import Theorems.hex_57.hex_1c.Thm_SingularityLab_Analysis_hasDerivAt_integral_of_sDeriv
import Theorems.hex_d1.hex_f2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_continuousAt_gA_box
import Theorems.hex_86.hex_f5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_continuousAt_rep_riem
import Theorems.hex_26.hex_75.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_hasDerivAt
import Theorems.hex_4e.hex_8f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_zero
import Theorems.hex_e8.hex_7e.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_integral_gPU_zero
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.hex_67.hex_f7.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialP_zero
import Theorems.hex_96.hex_b2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_readings_continuousAt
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
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1





variable (S)





/-- **§3 items 4–5** on a common `LocRep` box. -/
private theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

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

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



variable (S)







end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] in
/-- Slices of jointly continuous functions (abstract `f`, no unfolding). -/
private theorem continuousOn_slice {f : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)} (hf : ContinuousOn f A) {s : ℝ}
    {K : Set ℝ} (hK : ∀ t ∈ K, (s, t) ∈ A) : ContinuousOn (fun t => f (s, t)) K :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) hK





/-- **§4 `EnergyProps`** on a common box. -/
private theorem __p2m_sourceProof_d53a2ee436b4b1df (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) : SG23Spec.EnergyProps S γ V a b η L R := by
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hJ := S.radialJacobiProps hγ hV hη hLR hbox
  have hcE : ContinuousOn (fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2)
      (Ioo (-η) η ×ˢ Ioo L R) := fun p hp => by
    obtain ⟨hU, -, -⟩ := hJ.2.2.2 _ (chart_mem_atlas E (S.radialVar γ V p.1 p.2)) p hp
      (mem_chart_source E _)
    exact (S.continuousAt_gA_box hF (chart_mem_atlas E _) hp (mem_chart_source E _) hU
      hU).continuousWithinAt
  have hcP : ContinuousOn (fun p : ℝ × ℝ => SG23Spec.gPU S γ V p.1 p.2)
      (Ioo (-η) η ×ˢ Ioo L R) := fun p hp => by
    obtain ⟨hU, hP, -⟩ := hJ.2.2.2 _ (chart_mem_atlas E (S.radialVar γ V p.1 p.2)) p hp
      (mem_chart_source E _)
    exact (S.continuousAt_gA_box hF (chart_mem_atlas E _) hp (mem_chart_source E _) hP
      hU).continuousWithinAt
  have hcS : ContinuousOn (fun p : ℝ × ℝ => SG23Spec.gSecond S γ V p.1 p.2)
      (Ioo (-η) η ×ˢ Ioo L R) := fun p hp => by
    obtain ⟨hU, hP, hW⟩ := hJ.2.2.2 _ (chart_mem_atlas E (S.radialVar γ V p.1 p.2)) p hp
      (mem_chart_source E _)
    have h1 := S.continuousAt_gA_box hF (chart_mem_atlas E _) hp (mem_chart_source E _) hP hP
    have hRr := S.continuousAt_rep_riem hF (chart_mem_atlas E _) hp (mem_chart_source E _) hU hW
    have h2 := S.continuousAt_gA_box hF (A := fun t => S.riemA (S.radialCurve γ V t)
      (S.radialU γ V t) (S.radialW γ V t) (S.radialW γ V t)) (B := S.radialU γ V)
      (chart_mem_atlas E _) hp (mem_chart_source E _) hRr hU
    exact (h1.sub h2).continuousWithinAt
  have hd := fun s (hs : s ∈ Ioo (-η) η) t (ht : t ∈ Ioo L R) =>
    S.energy_hasDerivAt hγ hV hη hLR hbox hs ht
  have h0 := fun t (ht : t ∈ Ioo L R) => S.energy_zero hγ hV hη hLR hbox ht
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hII : IntervalIntegrable (S.indexDensity γ V) volume a b := by
    have hc := continuousOn_slice (f := fun p : ℝ × ℝ => SG23Spec.gSecond S γ V p.1 p.2) hcS
      (s := 0) (K := Icc a b) fun t ht => ⟨⟨by linarith, hη⟩, hab_sub ht⟩
    simp only at hc
    exact (hc.congr fun t ht => ((h0 t (hab_sub ht)).2.2).symm).intervalIntegrable_of_Icc hab.le
  have hIE : ∀ s ∈ Ioo (-η) η, IntervalIntegrable (fun t => S.energyDensity γ V s t) volume a b :=
    fun s hs => (continuousOn_slice (f := fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2) hcE
      (s := s) (K := Icc a b) fun t ht => ⟨hs, hab_sub ht⟩).intervalIntegrable_of_Icc hab.le
  set δ' : ℝ := 3 * η / 4 with hδ'_def
  have hIccsub : Icc (-δ') δ' ×ˢ Icc a b ⊆ Ioo (-η) η ×ˢ Ioo L R := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hab_sub hp.2⟩
  have hsη : ∀ s ∈ Ioo (-δ') δ', s ∈ Ioo (-η) η := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderE : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => S.energyDensity γ V σ t) (2 * SG23Spec.gPU S γ V s t) s :=
    fun s hs t ht => (hd s (hsη s hs) t (hab_sub ht)).1
  have hderP : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => SG23Spec.gPU S γ V σ t) (SG23Spec.gSecond S γ V s t) s :=
    fun s hs t ht => (hd s (hsη s hs) t (hab_sub ht)).2
  have hintE : ∀ s ∈ Ioo (-δ') δ', HasDerivAt (fun σ => ∫ t in a..b, S.energyDensity γ V σ t)
      (∫ t in a..b, 2 * SG23Spec.gPU S γ V s t) s := fun s hs =>
    Analysis.hasDerivAt_integral_of_sDeriv (f := fun p : ℝ × ℝ => S.energyDensity γ V p.1 p.2)
      (f₁ := fun p : ℝ × ℝ => 2 * SG23Spec.gPU S γ V p.1 p.2) hab.le (hcE.mono hIccsub)
      ((continuousOn_const.mul hcP).mono hIccsub) hderE hs
  have hintP : HasDerivAt (fun σ => ∫ t in a..b, SG23Spec.gPU S γ V σ t)
      (∫ t in a..b, SG23Spec.gSecond S γ V 0 t) 0 :=
    Analysis.hasDerivAt_integral_of_sDeriv (f := fun p : ℝ × ℝ => SG23Spec.gPU S γ V p.1 p.2)
      (f₁ := fun p : ℝ × ℝ => SG23Spec.gSecond S γ V p.1 p.2) hab.le (hcP.mono hIccsub)
      (hcS.mono hIccsub) hderP ⟨by linarith, by linarith⟩
  have hIform : (∫ t in a..b, SG23Spec.gSecond S γ V 0 t) = S.indexForm γ V a b :=
    intervalIntegral.integral_congr fun t ht =>
      (h0 t (hab_sub (show t ∈ Icc a b by rw [← huIcc]; exact ht))).2.2
  rw [hIform] at hintP
  refine ⟨fun t ht s hs => ⟨(hd s hs t ht).1, ((hd s hs t ht).2).const_mul 2⟩,
    fun t ht => ⟨(h0 t ht).1, by rw [(h0 t ht).2.1], by rw [(h0 t ht).2.2]⟩, hcE,
    continuousOn_const.mul hcP, continuousOn_const.mul hcS, hII, hIE, η / 2, by positivity,
    by linarith, fun s hs => ?_, S.integral_gPU_zero hγ hV hη hLR hbox hLa hbR hab hcP, hintP,
    fun s hs => ?_, hintP.const_mul 2⟩
  · have hs' : s ∈ Ioo (-δ') δ' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := (hintE s hs').const_mul (1 / 2)
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : (1 / 2 : ℝ) * (2 * ∫ t in a..b, SG23Spec.gPU S γ V s t) =
        ∫ t in a..b, SG23Spec.gPU S γ V s t := by ring
    rw [h3] at h2
    exact h2

  · have hs' : s ∈ Ioo (-δ') δ' := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := hintE s hs'
    rw [intervalIntegral.integral_const_mul] at h2
    exact h2

end LorentzSpacetimeC2



end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_d53a2ee436b4b1df) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_d53a2ee436b4b1df
