-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.exists_parallelAlong
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:16:57.207207+00:00
-- url     : https://prove2.me/submissions/14266a5c-cda0-46d5-9b5f-d62e420caab7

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
import Theorems.hex_66.hex_6b.Thm_SingularityLab_Analysis_exists_forward
import Theorems.hex_3c.hex_cb.Thm_SingularityLab_Analysis_hasDerivWithinAt_glue
import Theorems.hex_bd.hex_fd.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsParallelAlong_eqOn
import Theorems.hex_63.hex_6c.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_parallelAt_iff_chart
import Theorems.hex_ad.hex_cf.Thm_SingularityLab_Geometry_glue_exists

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




namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]



variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}





/-- Backward existence from `t₀` to `a` (time reflection of `exists_forward`). -/
private theorem exists_backward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc a t₀, HasDerivWithinAt α (A t (α t)) (Icc a t₀) t := by
  have hA' : ContinuousOn (fun s => -A (-s)) (Icc (-b) (-a)) := by
    refine (hA.comp continuousOn_neg fun s hs => ?_).neg
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨α, hα0, hα⟩ :=
    exists_forward hA' (t₀ := -t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ x₀
  refine ⟨fun t => α (-t), by simpa using hα0, fun t ht => ?_⟩
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc a t₀) (Icc (-t₀) (-a)) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := (hα (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
  simpa [Function.comp_def] using h1

/-- **Linear ODE existence on `[a,b]`** with initial time anywhere in `[a,b]`. -/
private theorem exists_linearODE_Icc (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  obtain ⟨α₁, h₁0, h₁⟩ := exists_backward hA ht₀ x₀
  obtain ⟨α₂, h₂0, h₂⟩ := exists_forward hA ht₀ x₀
  refine ⟨fun s => if s ≤ t₀ then α₁ s else α₂ s, by simp [h₁0], ?_⟩
  exact hasDerivWithinAt_glue ht₀.1 ht₀.2 h₁ h₂ (h₁0.trans h₂0.symm)

/-- **Linear ODE existence, two-sided derivatives.**  If `A` is continuous on an open,
order-connected `I ⊇ [c,d]`, then for `t₀ ∈ [c,d]` there is a solution with genuine
derivatives at every point of `[c,d]`. -/
private theorem exists_linearODE {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hA : ContinuousOn A I) {c d t₀ : ℝ} (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc c d, HasDerivAt α (A t (α t)) t := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hI c hc
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hI d hd
  have ha : c - ε₁ / 2 ∈ I := h₁ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hb : d + ε₂ / 2 ∈ I := h₂ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : Icc (c - ε₁ / 2) (d + ε₂ / 2) ⊆ I := hIc.out ha hb
  obtain ⟨α, hα0, hα⟩ := exists_linearODE_Icc (hA.mono hsub)
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ x₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  have htI : t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hα t htI).hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))

end SingularityLab.Analysis

end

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





















private theorem rep_pref {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {W : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : rep e γ (pref e γ W) t = W t :=
  trD_inv he (chart_mem_atlas E (γ t)) ht (mem_chart_source E (γ t)) (W t)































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



section Glue





variable {α β : Type*}



end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]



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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



































variable {M}



















variable (M)



/-- **Parallel transport existence** (chart level, compact subinterval; continuous coefficients). -/
private theorem exists_parallel {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) (v : E) :
    ∃ V : ℝ → E, V t₀ = v ∧
      ∀ t ∈ Icc c d, HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t := by
  have hcont : ContinuousOn (fun t => -M.Γ (γ t) (deriv γ t)) I := by
    intro t ht
    have h1 : ContinuousAt (fun s => M.Γ (γ s)) t :=
      (M.continuousAt_Γ (h.mem_U t ht)).comp (h.hasDerivAt t ht).continuousAt
    have h2 : ContinuousAt (deriv γ) t := (h.hasDerivAt_deriv t ht).continuousAt
    exact (h1.clm_apply h2).neg.continuousWithinAt
  obtain ⟨V, hV0, hV⟩ := Analysis.exists_linearODE h.isOpen
    (isPreconnected_iff_ordConnected.1 h.isPreconnected) hcont hc hd ht₀ v
  exact ⟨V, hV0, fun t ht => by simpa using hV t ht⟩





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

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























private theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)



private theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm



















private theorem ParallelAt.congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : S.ParallelAt γ V t) : S.ParallelAt γ W t :=
  ⟨alongDiffAt_congr h hV.1, (S.covDA_congr h).symm.trans hV.2⟩





/-- **Parallel transport along a space-time geodesic on its whole interval**, with arbitrary
initial vector (in the preferred chart at `γ t₀`). -/
private theorem __p2m_sourceProof_e4aaf2f629ddb98d {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (v : E) : ∃ V, S.IsParallelAlong γ V I ∧ V t₀ = v := by
  refine glue_exists hγ.2.1 (S.ParallelAt γ) (fun V t => V t)
    (fun h hV => ParallelAt.congr S h hV) (fun h => h.self_of_nhds) ?_
    (fun hKo hKc hKI hV hW s hs h0 => IsParallelAlong.eqOn S hγ hKo hKc hKI hV hW hs h0) ht₀ v
  intro t ht
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have hK : Ioo (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨Ioo (t - ε / 2) (t + ε / 2), isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, hK.trans hsub, fun s hs b => ?_⟩
  obtain ⟨W, hW0, hW⟩ := (S.metric _ hc).exists_parallel hg (c := t - ε / 2) (d := t + ε / 2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (t₀ := s) ⟨hs.1.le, hs.2.le⟩
    (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b)
  refine ⟨pref (chartAt E (γ t)) γ W, fun r hr => ?_, ?_⟩
  · have hrep : rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ W) =ᶠ[𝓝 r] W :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun r' hr' => rep_pref hc (hse r' (hK hr'))
    rw [S.parallelAt_iff_chart (hγ.curveDiffAt S (hsub (hK hr))) hc (hse r (hK hr)),
      hrep.self_of_nhds]
    exact (hW r ⟨hr.1.le, hr.2.le⟩).congr_of_eventuallyEq hrep
  · simp only [pref, hW0]
    exact trD_inv (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hse s (hK hs)) b





























end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_e4aaf2f629ddb98d) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_e4aaf2f629ddb98d
