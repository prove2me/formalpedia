-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:27:49.386401+00:00
-- url     : https://prove2.me/submissions/9ef45469-9444-4732-a561-70612c76bbc1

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
import Theorems.hex_57.hex_1c.Thm_SingularityLab_Analysis_hasDerivAt_integral_of_sDeriv
import Theorems.hex_84.hex_16.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energyProps
import Theorems.hex_26.hex_75.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_hasDerivAt
import Theorems.hex_4e.hex_8f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_zero
import Theorems.hex_3a.hex_e6.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_future_tube
import Theorems.hex_c1.hex_4a.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_gPU_zero_eq_zero
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps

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
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1





variable (S)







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

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

/-- **§5 `ProperTimeFreeProps`** on a common box: the SG-23 proper-time argument with the
endpoint clauses removed (no `V a = 0`, `V b = 0` hypothesis is consumed). -/
private theorem __p2m_sourceProof_464afdd5821f761c (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t))
    (horth : ∀ t ∈ Icc a b, S.gA γ V (vel γ) t = 0) :
    SG24Spec.ProperTimeFreeProps S γ V a b η := by
  obtain ⟨δ₀, hδ₀, hδ₀η, hgood⟩ :=
    S.future_tube hγ hV hη hLR hbox hLa hbR hab hunit hfut
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  set δ' : ℝ := 3 * δ₀ / 4 with hδ'_def
  have hK : Icc (-δ') δ' ×ˢ Icc a b ⊆ Ioo (-η) η ×ˢ Ioo L R := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hab_sub hp.2⟩
  have hneg : ∀ p ∈ Icc (-δ') δ' ×ˢ Icc a b, S.energyDensity γ V p.1 p.2 < 0 := fun p hp =>
    (hgood p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2 hp.2).1
  have hpos : ∀ p ∈ Icc (-δ') δ' ×ˢ Icc a b, 0 < 2 * √(-(S.energyDensity γ V p.1 p.2)) :=
    fun p hp => mul_pos two_pos (Real.sqrt_pos.2 (neg_pos.2 (hneg p hp)))
  have hcE := hE.2.2.1.mono hK
  have hcP := hE.2.2.2.1.mono hK
  have hcS := hE.2.2.2.2.1.mono hK
  have hcsq : ContinuousOn (fun p : ℝ × ℝ => √(-(S.energyDensity γ V p.1 p.2)))
      (Icc (-δ') δ' ×ˢ Icc a b) := hcE.neg.sqrt
  have hcden : ContinuousOn (fun p : ℝ × ℝ => 2 * √(-(S.energyDensity γ V p.1 p.2)))
      (Icc (-δ') δ' ×ˢ Icc a b) := continuousOn_const.mul hcsq
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
      (2 * √(-(S.energyDensity γ V p.1 p.2)))) (Icc (-δ') δ' ×ˢ Icc a b) :=
    hcP.neg.div hcden fun p hp => (hpos p hp).ne'
  have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
      ((-(2 * SG23Spec.gSecond S γ V p.1 p.2)) * (2 * √(-(S.energyDensity γ V p.1 p.2))) -
        (-(2 * SG23Spec.gPU S γ V p.1 p.2)) * (2 * ((-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
          (2 * √(-(S.energyDensity γ V p.1 p.2)))))) /
        (2 * √(-(S.energyDensity γ V p.1 p.2))) ^ 2) (Icc (-δ') δ' ×ˢ Icc a b) :=
    ((hcS.neg.mul hcden).sub (hcP.neg.mul (continuousOn_const.mul hc1))).div (hcden.pow 2)
      fun p hp => pow_ne_zero 2 (hpos p hp).ne'
  have hsη : ∀ s ∈ Ioo (-δ') δ', s ∈ Ioo (-η) η := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsq : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => √(-(S.energyDensity γ V σ t)))
        ((-(2 * SG23Spec.gPU S γ V s t)) / (2 * √(-(S.energyDensity γ V s t)))) s :=
    fun s hs t ht => (S.energy_hasDerivAt hγ hV hη hLR hbox (hsη s hs) (hab_sub ht)).1.neg.sqrt
      (neg_ne_zero.2 (hneg (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).ne)
  have hq : ∀ s ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b,
      HasDerivAt (fun σ => (-(2 * SG23Spec.gPU S γ V σ t)) / (2 * √(-(S.energyDensity γ V σ t))))
        (((-(2 * SG23Spec.gSecond S γ V s t)) * (2 * √(-(S.energyDensity γ V s t))) -
          (-(2 * SG23Spec.gPU S γ V s t)) * (2 * ((-(2 * SG23Spec.gPU S γ V s t)) /
            (2 * √(-(S.energyDensity γ V s t)))))) /
          (2 * √(-(S.energyDensity γ V s t))) ^ 2) s := fun s hs t ht => by
    have hd := S.energy_hasDerivAt hγ hV hη hLR hbox (hsη s hs) (hab_sub ht)
    exact ((hd.2.const_mul 2).neg).div ((hsq s hs t ht).const_mul 2)
      (hpos (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).ne'
  set L₁ : ℝ → ℝ := fun s => ∫ t in a..b,
    (-(2 * SG23Spec.gPU S γ V s t)) / (2 * √(-(S.energyDensity γ V s t))) with hL₁_def
  have hLd : ∀ s ∈ Ioo (-δ') δ', HasDerivAt
      (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b) (L₁ s) s := fun s hs =>
    Analysis.hasDerivAt_integral_of_sDeriv
      (f := fun p : ℝ × ℝ => √(-(S.energyDensity γ V p.1 p.2)))
      (f₁ := fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
        (2 * √(-(S.energyDensity γ V p.1 p.2)))) hab.le hcsq hc1 hsq hs
  have h0vals : ∀ t ∈ Icc a b, √(-(S.energyDensity γ V 0 t)) = 1 ∧
      SG23Spec.gPU S γ V 0 t = 0 ∧ SG23Spec.gSecond S γ V 0 t = S.indexDensity γ V t := by
    intro t ht
    have hz := S.energy_zero hγ hV hη hLR hbox (hab_sub ht)
    refine ⟨?_, S.gPU_zero_eq_zero hγ hV hη hLR hbox hLa hbR hab horth t ht, hz.2.2⟩
    rw [hz.1, hunit t ht, neg_neg, Real.sqrt_one]
  have hL₁0 : L₁ 0 = 0 := by
    simp only [hL₁_def]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      have h := h0vals t (by rwa [huIcc] at ht)
      simp only
      rw [h.2.1]; simp]
    simp
  have hL₁d : HasDerivAt L₁ (-S.indexForm γ V a b) 0 := by
    have h := Analysis.hasDerivAt_integral_of_sDeriv
      (f := fun p : ℝ × ℝ => (-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
        (2 * √(-(S.energyDensity γ V p.1 p.2))))
      (f₁ := fun p : ℝ × ℝ =>
        ((-(2 * SG23Spec.gSecond S γ V p.1 p.2)) * (2 * √(-(S.energyDensity γ V p.1 p.2))) -
          (-(2 * SG23Spec.gPU S γ V p.1 p.2)) * (2 * ((-(2 * SG23Spec.gPU S γ V p.1 p.2)) /
            (2 * √(-(S.energyDensity γ V p.1 p.2)))))) /
          (2 * √(-(S.energyDensity γ V p.1 p.2))) ^ 2) hab.le hc1 hc2 hq
      (s₀ := 0) ⟨by linarith, by linarith⟩
    have hval : (∫ t in a..b,
        ((-(2 * SG23Spec.gSecond S γ V 0 t)) * (2 * √(-(S.energyDensity γ V 0 t))) -
          (-(2 * SG23Spec.gPU S γ V 0 t)) * (2 * ((-(2 * SG23Spec.gPU S γ V 0 t)) /
            (2 * √(-(S.energyDensity γ V 0 t)))))) /
          (2 * √(-(S.energyDensity γ V 0 t))) ^ 2) = -S.indexForm γ V a b := by
      show _ = -(∫ t in a..b, S.indexDensity γ V t)
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h := h0vals t (by rwa [huIcc] at ht)
      show _ = -(S.indexDensity γ V t)
      rw [h.1, h.2.1, h.2.2]
      ring
    rw [hval] at h

    exact h
  have hδ : 0 < δ₀ / 2 := by positivity
  refine ⟨δ₀ / 2, hδ, by linarith, fun s hs => ?_, ?_, L₁,
    fun s hs => hLd s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hL₁0, hL₁d⟩
  · have hsI : s ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsη' : s ∈ Ioo (-η) η := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    intro t ht
    obtain ⟨h1, h2⟩ := hF.2.2.2.1 s hsη' t (hab_sub ht)
    exact ⟨h1, h2, (hgood s hsI t ht).1, (hgood s hsI t ht).2⟩
  · show (∫ t in a..b, √(-(S.gA (S.radialSlice γ V 0) (vel (S.radialSlice γ V 0))
      (vel (S.radialSlice γ V 0)) t))) = b - a
    rw [radialSlice_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
      simp only
      rw [hunit t (by rwa [huIcc] at ht), neg_neg, Real.sqrt_one]]
    simp

end LorentzSpacetimeC2





end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_464afdd5821f761c) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_464afdd5821f761c
