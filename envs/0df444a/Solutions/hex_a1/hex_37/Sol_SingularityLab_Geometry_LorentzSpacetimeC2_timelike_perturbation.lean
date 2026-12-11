-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.timelike_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:04:56.557998+00:00
-- url     : https://prove2.me/submissions/f5051c95-34ce-497e-b1ed-a4b319a70fd9

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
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
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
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
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_43.hex_c1.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_perturb_constants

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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT











end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}































/-- Future-direction test with any future timelike reference vector `T₀` at `y`. -/
private theorem coneT_of_ref {y T₀ u : E} (hy : y ∈ e.target) (hT₀ : S.coneT e he y T₀)
    (hu : (S.metric e he).g y u u < 0) (hTu : (S.metric e he).g y T₀ u < 0) :
    S.coneT e he y u := by
  have hb := isLorentzian_target (S := S) (he := he) hy

  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨hu, ?_⟩
  exact cone_same_C2 hb hT₀.1 (timeField_neg_target hy) (by rw [hb.symm]; exact hT₀.2)
    hu.le hu0 hTu

end LorentzSpacetimeC2







end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem continuousAt_deriv_of_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ((hf.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt (hv.mem_nhds hxv)



namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}















/-- **Short causal pieces are limits of timelike pieces with the same start.** -/
private theorem __p2m_sourceProof_5b45b6b5cfbc29ab {η : ℝ → E} {a b : ℝ} (_hab : a ≤ b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) {O : Set E} (hO : IsOpen O) (hOt : O ⊆ e.target)
    (hηO : ∀ t ∈ Icc a b, η t ∈ O) (hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t))
    {T₀ : E} (hT₀ : ∀ y ∈ O, S.coneT e he y T₀) :
    ∃ h > 0, ∃ δ₀ > 0, ∀ a' ∈ Icc a b, ∀ δ ∈ Ioc 0 δ₀, ∀ t ∈ Icc a b, a' ≤ t → t ≤ a' + h →
      η t + (δ * (t - a')) • T₀ ∈ O ∧
      S.coneT e he (η t + (δ * (t - a')) • T₀) (deriv η t + δ • T₀) := by
  set M := S.metric e he with hMdef
  have hηc : ContinuousOn η (Icc a b) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hK : IsCompact (η '' Icc a b) := isCompact_Icc.image_of_continuousOn hηc
  have hKO : η '' Icc a b ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact hηO t ht
  obtain ⟨ε₁, hε₁, L, hL, c₁, hc₁, c₂, hc₂, hball, hlip, hc₁b, hc₂b⟩ :=
    perturb_constants hK hO hOt hKO hT₀
  have hdc : ContinuousOn (deriv η) (Icc a b) := fun t ht =>
    (continuousAt_deriv_of_c1 (hη t ht)).continuousWithinAt
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  set τ := ‖T₀‖
  set A := max Kv 0 + τ + 1
  have hA : 0 < A := by positivity
  set m := min c₁ (c₂ / 2)
  have hm : 0 < m := lt_min hc₁ (by positivity)
  set den := L * τ * A * (1 + τ) + 1
  have hden : 0 < den := by positivity
  set h := m / den
  have hh : 0 < h := div_pos hm hden
  have hB : L * h * τ * A * (1 + τ) ≤ m := by
    have : L * h * τ * A * (1 + τ) = h * (den - 1) := by simp only [den]; ring
    rw [this]
    have : h * den = m := by simp only [h]; field_simp
    nlinarith
  set δ₀ := min 1 (ε₁ / (h * τ + 1))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (div_pos hε₁ (by positivity))
  refine ⟨h, hh, δ₀, hδ₀, fun a' ha' δ hδ t ht hat hth => ?_⟩
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδpos : 0 < δ := hδ.1
  set y := η t
  have hy : y ∈ η '' Icc a b := ⟨t, ht, rfl⟩
  set sp := t - a'
  have hs0 : 0 ≤ sp := sub_nonneg.2 hat
  have hsh : sp ≤ h := by simp only [sp]; linarith
  set Δ := (δ * sp) • T₀
  have hΔ : ‖Δ‖ ≤ δ * h * τ := by
    simp only [Δ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδpos.le hs0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsh hδpos.le) (norm_nonneg _)
  have hΔε : ‖Δ‖ ≤ ε₁ := by
    refine hΔ.trans ?_
    have h1 : δ ≤ ε₁ / (h * τ + 1) := hδ.2.trans (min_le_right _ _)
    have h2 : δ * (h * τ + 1) ≤ ε₁ := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hδpos.le (mul_nonneg hh.le (norm_nonneg T₀))]
  have hy' : y + Δ ∈ Metric.closedBall y ε₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hΔε
  have hyO : y + Δ ∈ O := hball y hy hy'
  refine ⟨hyO, ?_⟩
  set v := deriv η t
  have hv : ‖v‖ ≤ max Kv 0 := (hKv t ht).trans (le_max_left _ _)
  set u := v + δ • T₀
  have hu : ‖u‖ ≤ ‖v‖ + δ * τ := by
    simp only [u]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
  have hGdiff : ‖M.g (y + Δ) - M.g y‖ ≤ L * (δ * h * τ) := by
    have := hlip y hy (y + Δ) hy'
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left hΔ hL)
  have hyt : y ∈ e.target := hOt (hKO hy)
  have hsym : M.g y v T₀ = M.g y T₀ v := (isLorentzian_target (S := S) (he := he) hyt).symm _ _
  have hvT : M.g y T₀ v ≤ -c₁ * ‖v‖ := hc₁b y hy v (hcone t ht)
  have hTT : M.g y T₀ T₀ ≤ -c₂ := hc₂b y hy
  have hvv : M.g y v v ≤ 0 := (hcone t ht).1
  have hkey : L * h * τ * A * (‖v‖ + δ * τ) ≤ m * (‖v‖ + δ) := by
    have h1 : ‖v‖ + δ * τ ≤ (1 + τ) * (‖v‖ + δ) := by
      nlinarith [norm_nonneg v, norm_nonneg T₀, hδpos.le]
    have h2 : 0 ≤ L * h * τ * A := by positivity
    calc L * h * τ * A * (‖v‖ + δ * τ) ≤ L * h * τ * A * ((1 + τ) * (‖v‖ + δ)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = (L * h * τ * A * (1 + τ)) * (‖v‖ + δ) := by ring
      _ ≤ m * (‖v‖ + δ) := mul_le_mul_of_nonneg_right hB (by positivity)
  have hvA : ‖v‖ + δ * τ ≤ A := by
    have : δ * τ ≤ τ := by nlinarith [norm_nonneg T₀]
    simp only [A]; linarith
  have hm1 : m ≤ c₁ := min_le_left _ _
  have hm2 : m ≤ c₂ / 2 := min_le_right _ _
  have hi : M.g (y + Δ) u u < 0 := by
    have e1 : M.g (y + Δ) u u = M.g y u u + (M.g (y + Δ) - M.g y) u u := by
      simp [sub_apply]
    have e2 : M.g y u u = M.g y v v + 2 * δ * M.g y T₀ v + δ ^ 2 * M.g y T₀ T₀ := by
      simp only [u, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]; ring
    have e3 : (M.g (y + Δ) - M.g y) u u ≤ L * (δ * h * τ) * ‖u‖ ^ 2 := by
      calc (M.g (y + Δ) - M.g y) u u ≤ ‖(M.g (y + Δ) - M.g y) u u‖ :=
            (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖M.g (y + Δ) - M.g y‖ * ‖u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ L * (δ * h * τ) * ‖u‖ * ‖u‖ := by gcongr
        _ = L * (δ * h * τ) * ‖u‖ ^ 2 := by ring
    have e4 : ‖u‖ ^ 2 ≤ A * (‖v‖ + δ * τ) := by
      calc ‖u‖ ^ 2 ≤ (‖v‖ + δ * τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        _ = (‖v‖ + δ * τ) * (‖v‖ + δ * τ) := sq _
        _ ≤ A * (‖v‖ + δ * τ) := mul_le_mul_of_nonneg_right hvA (by positivity)
    have e5 : L * (δ * h * τ) * ‖u‖ ^ 2 ≤ δ * (m * (‖v‖ + δ)) := by
      calc L * (δ * h * τ) * ‖u‖ ^ 2 ≤ L * (δ * h * τ) * (A * (‖v‖ + δ * τ)) :=
            mul_le_mul_of_nonneg_left e4 (by positivity)
        _ = δ * (L * h * τ * A * (‖v‖ + δ * τ)) := by ring
        _ ≤ δ * (m * (‖v‖ + δ)) := mul_le_mul_of_nonneg_left hkey hδpos.le
    have t1 : 2 * δ * M.g y T₀ v ≤ -(2 * δ * c₁ * ‖v‖) := by
      have := mul_le_mul_of_nonneg_left hvT (by positivity : (0 : ℝ) ≤ 2 * δ); linarith
    have t2 : δ ^ 2 * M.g y T₀ T₀ ≤ -(δ ^ 2 * c₂) := by
      have := mul_le_mul_of_nonneg_left hTT (sq_nonneg δ); linarith
    have t4 : δ * (m * (‖v‖ + δ)) ≤ δ * c₁ * ‖v‖ + δ ^ 2 * (c₂ / 2) := by
      have a1 : δ * m * ‖v‖ ≤ δ * c₁ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hδpos.le) (norm_nonneg v)
      have a2 : δ * m * δ ≤ δ * (c₂ / 2) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hδpos.le) hδpos.le
      calc δ * (m * (‖v‖ + δ)) = δ * m * ‖v‖ + δ * m * δ := by ring
        _ ≤ δ * c₁ * ‖v‖ + δ * (c₂ / 2) * δ := add_le_add a1 a2
        _ = δ * c₁ * ‖v‖ + δ ^ 2 * (c₂ / 2) := by ring
    have t5 : 0 < δ ^ 2 * (c₂ / 2) := by positivity
    have t6 : 0 ≤ δ * c₁ * ‖v‖ := by positivity
    rw [e1, e2]
    linarith [e3.trans e5]
  have hii : M.g (y + Δ) T₀ u < 0 := by
    have e1 : M.g (y + Δ) T₀ u = M.g y T₀ u + (M.g (y + Δ) - M.g y) T₀ u := by
      simp [sub_apply]
    have e2 : M.g y T₀ u = M.g y T₀ v + δ * M.g y T₀ T₀ := by
      simp only [u, map_add, map_smul, smul_eq_mul]
    have e3 : (M.g (y + Δ) - M.g y) T₀ u ≤ L * (δ * h * τ) * τ * ‖u‖ := by
      calc (M.g (y + Δ) - M.g y) T₀ u ≤ ‖(M.g (y + Δ) - M.g y) T₀ u‖ :=
            (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
        _ ≤ ‖M.g (y + Δ) - M.g y‖ * ‖T₀‖ * ‖u‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ L * (δ * h * τ) * τ * ‖u‖ := by gcongr
    have e4 : L * (δ * h * τ) * τ * ‖u‖ ≤ δ * (m * (‖v‖ + δ)) := by
      have hτA : τ ≤ A := by simp only [A]; linarith [le_max_right Kv 0]
      have h1 : τ * ‖u‖ ≤ A * (‖v‖ + δ * τ) := mul_le_mul hτA hu (norm_nonneg _) hA.le
      calc L * (δ * h * τ) * τ * ‖u‖ = L * (δ * h * τ) * (τ * ‖u‖) := by ring
        _ ≤ L * (δ * h * τ) * (A * (‖v‖ + δ * τ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ * (L * h * τ * A * (‖v‖ + δ * τ)) := by ring
        _ ≤ δ * (m * (‖v‖ + δ)) := mul_le_mul_of_nonneg_left hkey hδpos.le
    have t1 : δ * M.g y T₀ T₀ ≤ -(δ * c₂) := by
      have := mul_le_mul_of_nonneg_left hTT hδpos.le; linarith
    have t4 : δ * (m * (‖v‖ + δ)) ≤ δ * c₁ * ‖v‖ + δ * (c₂ / 2) := by
      have a1 : δ * m * ‖v‖ ≤ δ * c₁ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hδpos.le) (norm_nonneg v)
      have a2 : δ * m * δ ≤ δ * (c₂ / 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm2 hδpos.le) hδ1 hδpos.le (by positivity)
      calc δ * (m * (‖v‖ + δ)) = δ * m * ‖v‖ + δ * m * δ := by ring
        _ ≤ δ * c₁ * ‖v‖ + δ * (c₂ / 2) * 1 := add_le_add a1 a2
        _ = δ * c₁ * ‖v‖ + δ * (c₂ / 2) := by ring
    have t5 : δ * c₁ * ‖v‖ ≤ c₁ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hc₁.le (norm_nonneg v))
      calc δ * c₁ * ‖v‖ = δ * (c₁ * ‖v‖) := by ring
        _ ≤ 1 * (c₁ * ‖v‖) := this
        _ = c₁ * ‖v‖ := one_mul _
    have t6 : 0 < δ * (c₂ / 2) := by positivity
    rw [e1, e2]
    linarith [e3.trans e4]
  exact coneT_of_ref (hOt hyO) (hT₀ _ hyO) hi hii









end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_5b45b6b5cfbc29ab) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_5b45b6b5cfbc29ab
