-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.matrixInit
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:18:05.1809+00:00
-- url     : https://prove2.me/submissions/2ff97ad0-896d-46bf-add5-adda356edde9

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
import Theorems.hex_0b.hex_80.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_eqOn_two
import Theorems.hex_dd.hex_47.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_perp
import Theorems.hex_bf.hex_a5.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_jacobi_local_solvable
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
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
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

private theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

private theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm





































private theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨⟨alongDiffAt_congr h hJ.1.1, alongDiffAt_congr hc hJ.1.2⟩, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2







private theorem IsJacobiAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) : EqOn J₁ J₂ K :=
  fun _ hr => (SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ hKo hKc hKI h₁ h₂ hs hJ hP hr).1



/-- **Jacobi fields along a space-time geodesic on its whole interval** with arbitrary initial data
`(J(t₀), D_tJ(t₀))`. -/
private theorem exists_jacobiAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (j p : E) : ∃ J, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p := by
  obtain ⟨J, hJ, h0⟩ := glue_exists hγ.2.1 (S.JacobiAt γ) (fun J t => (J t, S.covDA γ J t))
    (fun h hJ => JacobiAt.congr S h hJ)
    (fun h => by simp only [h.self_of_nhds, S.covDA_congr h])
    (fun t ht => S.jacobi_local_solvable hγ t ht)
    (fun hKo hKc hKI hJ₁ hJ₂ s hs h0 => IsJacobiAlong.eqOn S hγ hKo hKc hKI hJ₁ hJ₂ hs
      (congrArg Prod.fst h0) (congrArg Prod.snd h0)) ht₀ (j, p)
  exact ⟨J, hJ, congrArg Prod.fst h0, congrArg Prod.snd h0⟩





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

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

































/-- Jacobi columns realising arbitrary `A₀`, `P₀` relative to any frame `e` orthogonal to `γ'` at
`t₀`; orthogonality to `γ'` propagates. -/
private theorem __p2m_sourceProof_ce1997fdbedddf3d {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {e : Fin d → ℝ → E}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hperp : ∀ i, S.gA γ (vel γ) (e i) t₀ = 0)
    (hon : ∀ i j, S.gA γ (e i) (e j) t₀ = if i = j then 1 else 0)
    (A₀ P₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
      (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
      (∀ j, J j t₀ = ∑ i, A₀ i j • e i t₀) ∧ (∀ j, S.covDA γ (J j) t₀ = ∑ i, P₀ i j • e i t₀) ∧
      S.jacobiMatA γ e J t₀ = A₀ ∧ S.jacobiMatA' γ e J t₀ = P₀ := by
  choose J hJ using fun j => S.exists_jacobiAlong hγ ht₀ (∑ i, A₀ i j • e i t₀)
    (∑ i, P₀ i j • e i t₀)
  have hlin : ∀ (v : E) (c : Fin d → ℝ),
      (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) v (∑ i, c i • e i t₀) =
        ∑ i, c i * (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) v (e i t₀) := fun v c => by
    simp only [map_sum, map_smul, smul_eq_mul]
  have h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0 := fun j => by
    simp only [gA, (hJ j).2.1, hlin]
    exact Finset.sum_eq_zero fun i _ => by rw [show (S.met (γ t₀)).g _ (vel γ t₀) (e i t₀) = 0
      from hperp i, mul_zero]
  have h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0 := fun j => by
    simp only [gA, (hJ j).2.2, hlin]
    exact Finset.sum_eq_zero fun i _ => by rw [show (S.met (γ t₀)).g _ (vel γ t₀) (e i t₀) = 0
      from hperp i, mul_zero]
  have hmat : ∀ (c : Fin d → ℝ) (k : Fin d),
      (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e k t₀) (∑ i, c i • e i t₀) = c k := by
    intro c k
    rw [hlin]
    simp only [show ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e k t₀) (e i t₀) =
      if k = i then 1 else 0 from fun i => hon k i, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨J, fun j => (hJ j).1,
    fun j t ht => IsJacobiAlong.perp S hγ (hJ j).1 ht₀ (h0 j) (h1 j) ht,
    fun j => (hJ j).2.1, fun j => (hJ j).2.2, ?_, ?_⟩
  · ext k j
    simp only [jacobiMatA, gA, (hJ j).2.1, hmat]
  · ext k j
    simp only [jacobiMatA', gA, (hJ j).2.2, hmat]





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_ce1997fdbedddf3d) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_ce1997fdbedddf3d
