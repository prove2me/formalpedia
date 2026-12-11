-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.variation_of_flow
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:30:59.319524+00:00
-- url     : https://prove2.me/submissions/af1b119d-fc4b-4763-8828-1c8a759fe8e8

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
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
import Theorems.hex_fe.hex_71.Thm_SingularityLab_Geometry_LorentzMetricC2_sprayDeriv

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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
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

variable (M : LorentzMetricC2 E) {x : E}













variable [FiniteDimensional ℝ E]



















private theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)







end LorentzMetricC2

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







/-- `DΓ` is symmetric in its last two slots. -/
private theorem DΓ_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.Γ x z u v = fderiv ℝ M.Γ x z v u := by
  have h : (fun y => M.Γ y u v) =ᶠ[𝓝 x] (fun y => M.Γ y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.Γ_symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_Γ hx), fderiv_apply₂ (M.differentiableAt_Γ hx)] at h2



























variable {M}







/-- A solution `(J, P)` of the first-order system on an open set: `covD J = P` and `J` is a Jacobi
field. -/
private theorem isJacobiField_of_sys {γ J P : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : ∀ t ∈ K, HasDerivAt J (P t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt P (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (P t)) t) :
    (∀ t ∈ K, M.covD γ J t = P t) ∧ M.IsJacobiField γ J K := by
  have hcov : ∀ t ∈ K, M.covD γ J t = P t := fun t ht => by
    simp only [covD, (h t ht).1.deriv]; abel
  refine ⟨hcov, fun t ht => ?_⟩
  have hev : M.covD γ J =ᶠ[𝓝 t] P := Filter.mem_of_superset (hK.mem_nhds ht) hcov
  refine ⟨(h t ht).1.differentiableAt, ((h t ht).2.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
      M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
  rw [this, hev.deriv_eq, (h t ht).2.deriv, hev.self_of_nhds]
  abel











variable (M)









end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasDerivAt_prod_fst {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).1) σ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

private theorem hasDerivAt_prod_snd {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).2) σ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)





/-- The position of an actual spray solution is an actual geodesic, with velocity its derivative. -/
private theorem isGeodesic_of_spray {σ : ℝ → E × E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIn : I.Nonempty) (hmem : ∀ t ∈ I, σ t ∈ M.phaseDom)
    (hσ : ∀ t ∈ I, HasDerivAt σ (M.geodesicField (σ t)) t) :
    M.IsGeodesic (fun t => (σ t).1) I ∧ ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := by
  have hd : ∀ t ∈ I, HasDerivAt (fun τ => (σ τ).1) (σ t).2 t := fun t ht =>
    hasDerivAt_prod_fst (hσ t ht)
  have hderiv : ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := fun t ht => (hd t ht).deriv
  refine ⟨⟨hI, hIc, hIn, fun t ht => (hmem t ht).1, fun t ht => by rw [hderiv t ht]; exact hd t ht,
    fun t ht => ?_⟩, hderiv⟩
  have hev : deriv (fun τ => (σ τ).1) =ᶠ[𝓝 t] fun τ => (σ τ).2 :=
    Filter.mem_of_superset (hI.mem_nhds ht) hderiv
  rw [hderiv t ht]
  exact (hasDerivAt_prod_snd (hσ t ht)).congr_of_eventuallyEq hev



/-- The Jacobi-system algebra for `P = Z + Γ(v,W)` (only `Γ` and `DΓ` symmetry; no `D²Γ`). -/
private theorem jacobi_algebra {x : E} (hx : x ∈ M.U) (v W Z : E) :
    (-(fderiv ℝ M.Γ x W v v) - M.Γ x Z v - M.Γ x v Z) +
        ((fderiv ℝ M.Γ x v v + M.Γ x (-(M.Γ x v v))) W + M.Γ x v Z) =
      -M.riem x W v v - M.Γ x v (Z + M.Γ x v W) := by
  simp only [riem, map_neg, neg_apply, add_apply, map_add]
  rw [M.DΓ_symm hx v W v, M.Γ_symm hx W (M.Γ x v v), M.Γ_symm hx v Z, M.Γ_symm hx W v]
  abel

variable {M}

/-- **First variation of the actual phase flow along a curve of data**: actual parameter
derivatives, their linearized spray equation, `D_tW = Z + Γ(v,W)`, the Jacobi equation and the
initial data `(j, w + Γ(x₀)(v₀,j))`. -/
private theorem __p2m_sourceProof_c37f366a2b68da79 {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}
    (hΦ : M.IsC1PhaseFlow t₀ ε V Φ)
    (hY : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z)
    (hY0 : ∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E))
    (hYd : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
      HasDerivAt (fun τ => initDeriv Φ τ z h)
        (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzV : ∀ s ∈ Ioo (-δ) δ, zc s ∈ V)
    (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ)) :
    (∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) (Ioo (t₀ - ε) (t₀ + ε))) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Φ (q.2, zc q.1)) (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
    (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      (varPos Φ zc t, varVel Φ zc t) = initDeriv Φ t (zc 0) (deriv zc 0) ∧
      HasDerivAt (varPos Φ zc) (varVel Φ zc t) t ∧
      HasDerivAt (varVel Φ zc)
        (-(fderiv ℝ M.Γ (Φ (t, zc 0)).1 (varPos Φ zc t) (Φ (t, zc 0)).2 (Φ (t, zc 0)).2) -
          M.Γ (Φ (t, zc 0)).1 (varVel Φ zc t) (Φ (t, zc 0)).2 -
          M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varVel Φ zc t)) t ∧
      M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t =
        varVel Φ zc t + M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
    M.IsJacobiField (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) (Ioo (t₀ - ε) (t₀ + ε)) ∧
    varPos Φ zc t₀ = (deriv zc 0).1 ∧
    M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t₀ =
      (deriv zc 0).2 + M.Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 := by
  set I := Ioo (t₀ - ε) (t₀ + ε)
  have hε := hΦ.pos
  have ht₀ : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hz0 : zc 0 ∈ V := hzV 0 h0δ
  set z0 := zc 0
  set h := deriv zc 0
  have hgeo : ∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) I ∧
      ∀ t ∈ I, deriv (fun τ => (Φ (τ, zc s)).1) t = (Φ (t, zc s)).2 := fun s hs =>
    M.isGeodesic_of_spray isOpen_Ioo isPreconnected_Ioo ⟨t₀, ht₀⟩
      (fun t ht => hΦ.mem _ (hzV s hs) t ht) (fun t ht => hΦ.ode _ (hzV s hs) t ht)
  have hzd : HasDerivAt zc h 0 :=
    ((hzc.differentiableOn one_ne_zero) 0 h0δ).differentiableAt
      (isOpen_Ioo.mem_nhds h0δ) |>.hasDerivAt
  have hcomp : ∀ t ∈ I, HasDerivAt (fun s => Φ (t, zc s)) (initDeriv Φ t z0 h) 0 :=
    fun t ht => (hY z0 hz0 t ht).comp_hasDerivAt (0 : ℝ) hzd
  have hWZ : ∀ t ∈ I, varPos Φ zc t = (initDeriv Φ t z0 h).1 ∧
      varVel Φ zc t = (initDeriv Φ t z0 h).2 := fun t ht =>
    ⟨(hasDerivAt_prod_fst (hcomp t ht)).deriv, (hasDerivAt_prod_snd (hcomp t ht)).deriv⟩
  have hU : ∀ t ∈ I, (Φ (t, z0)).1 ∈ M.U := fun t ht => (hΦ.mem z0 hz0 t ht).1
  -- the linearized spray along the central solution
  have hDG : ∀ t ∈ I, fderiv ℝ M.geodesicField (Φ (t, z0)) (initDeriv Φ t z0 h) =
      ((initDeriv Φ t z0 h).2,
        -(fderiv ℝ M.Γ (Φ (t, z0)).1 (initDeriv Φ t z0 h).1 (Φ (t, z0)).2 (Φ (t, z0)).2) -
          M.Γ (Φ (t, z0)).1 (initDeriv Φ t z0 h).2 (Φ (t, z0)).2 -
          M.Γ (Φ (t, z0)).1 (Φ (t, z0)).2 (initDeriv Φ t z0 h).2) := fun t ht =>
    (M.sprayDeriv (hU t ht) (Φ (t, z0)).2).2 _ _
  have hWd : ∀ t ∈ I, HasDerivAt (varPos Φ zc) (varVel Φ zc t) t := by
    intro t ht
    have hev : varPos Φ zc =ᶠ[𝓝 t] fun τ => (initDeriv Φ τ z0 h).1 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ => (hWZ τ hτ).1
    have := hasDerivAt_prod_fst (hYd z0 hz0 t ht h)
    rw [hDG t ht] at this
    rw [(hWZ t ht).2]
    exact this.congr_of_eventuallyEq hev
  have hZd : ∀ t ∈ I, HasDerivAt (varVel Φ zc)
      (-(fderiv ℝ M.Γ (Φ (t, z0)).1 (varPos Φ zc t) (Φ (t, z0)).2 (Φ (t, z0)).2) -
        M.Γ (Φ (t, z0)).1 (varVel Φ zc t) (Φ (t, z0)).2 -
        M.Γ (Φ (t, z0)).1 (Φ (t, z0)).2 (varVel Φ zc t)) t := by
    intro t ht
    have hev : varVel Φ zc =ᶠ[𝓝 t] fun τ => (initDeriv Φ τ z0 h).2 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ => (hWZ τ hτ).2
    have := hasDerivAt_prod_snd (hYd z0 hz0 t ht h)
    rw [hDG t ht] at this
    rw [(hWZ t ht).1, (hWZ t ht).2]
    exact this.congr_of_eventuallyEq hev
  set c : ℝ → E := fun τ => (Φ (τ, z0)).1
  set v : ℝ → E := fun τ => (Φ (τ, z0)).2
  have hcd : ∀ t ∈ I, deriv c t = v t := (hgeo 0 h0δ).2
  have hcov : ∀ t ∈ I, M.covD c (varPos Φ zc) t =
      varVel Φ zc t + M.Γ (c t) (v t) (varPos Φ zc t) := fun t ht => by
    simp only [covD, (hWd t ht).deriv, hcd t ht]
  -- the Jacobi equation from the first-order system with `P = Z + Γ(v,W)`
  set P : ℝ → E := fun τ => varVel Φ zc τ + M.Γ (c τ) (v τ) (varPos Φ zc τ)
  have hsys : ∀ t ∈ I, HasDerivAt (varPos Φ zc) (P t - M.Γ (c t) (deriv c t) (varPos Φ zc t)) t ∧
      HasDerivAt P (-M.riem (c t) (varPos Φ zc t) (deriv c t) (deriv c t) -
        M.Γ (c t) (deriv c t) (P t)) t := by
    intro t ht
    rw [hcd t ht]
    refine ⟨(hWd t ht).congr_deriv (by simp [P]), ?_⟩
    have hcD : HasDerivAt c (v t) t := hasDerivAt_prod_fst (hΦ.ode z0 hz0 t ht)
    have hvD : HasDerivAt v (-M.Γ (c t) (v t) (v t)) t := hasDerivAt_prod_snd (hΦ.ode z0 hz0 t ht)
    have hA0 := (M.differentiableAt_Γ (hU t ht)).hasFDerivAt.comp_hasDerivAt t hcD
    have hA : HasDerivAt (fun τ => M.Γ (c τ)) (fderiv ℝ M.Γ (c t) (v t)) t := hA0
    have hB := (hA.clm_apply hvD).clm_apply (hWd t ht)
    have hP := (hZd t ht).add hB
    refine hP.congr_deriv ?_
    have := M.jacobi_algebra (hU t ht) (v t) (varPos Φ zc t) (varVel Φ zc t)
    simp only [P]
    rw [← this]
  obtain ⟨hcovP, hjac⟩ := M.isJacobiField_of_sys isOpen_Ioo hsys
  have hinit := hY0 z0 hz0
  have hY0h : initDeriv Φ t₀ z0 h = h := by rw [hinit]; rfl
  have hΦ0 : Φ (t₀, z0) = z0 := hΦ.init z0 hz0
  refine ⟨fun s hs => (hgeo s hs).1, ?_, fun t ht => ⟨?_, hWd t ht, hZd t ht, hcov t ht⟩, hjac,
    ?_, ?_⟩
  · have hg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (q.2, zc q.1)) (Ioo (-δ) δ ×ˢ I) :=
      contDiffOn_snd.prodMk (hzc.comp contDiffOn_fst fun q hq => hq.1)
    exact hΦ.c1.comp hg fun q hq => ⟨hq.2, hzV q.1 hq.1⟩
  · rw [(hWZ t ht).1, (hWZ t ht).2]
  · rw [(hWZ t₀ ht₀).1, hY0h]
  · rw [hcov t₀ ht₀, (hWZ t₀ ht₀).1, (hWZ t₀ ht₀).2, hY0h]
    simp only [c, v, hΦ0]

end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_c37f366a2b68da79) := @SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_c37f366a2b68da79
