-- Prove2me | solution 1 for SingularityLab.Analysis.exists_c1_flow
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:27:34.411356+00:00
-- url     : https://prove2.me/submissions/9fe11e5e-3bee-40d2-92cf-469f25db112c

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_23.hex_52.Thm_SingularityLab_Analysis_LocalFlowData_contDiffOn_flow
import Theorems.hex_b6.hex_1d.Thm_SingularityLab_Analysis_LocalFlowData_continuousOn_Y
import Theorems.hex_c3.hex_9b.Thm_SingularityLab_Analysis_LocalFlowData_deriv_estimate
import Theorems.hex_52.hex_50.Thm_SingularityLab_Analysis_LocalFlowData_eqOn_of_solution
import Theorems.hex_19.hex_71.Thm_SingularityLab_Analysis_LocalFlowData_hasFDerivAt_joint
import Theorems.hex_5a.hex_bf.Thm_SingularityLab_Analysis_exists_localFlowData

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]





namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

private theorem mem_W (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F} (hx : x ∈ closedBall x₀ r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) : α x t ∈ W :=
  D.hRW (D.mem x hx t ht)













end LocalFlowData

end SingularityLab.Analysis

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

/-- `Y x t` is the actual Fréchet derivative of `y ↦ α y t` at every interior initial point. -/
private theorem hasFDerivAt_data (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ ball x₀ r) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    HasFDerivAt (fun y => α y t) (Y x t) x := by
  have hxc : x ∈ closedBall x₀ r := ball_subset_closedBall hx
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  obtain ⟨δ, hδ, h⟩ := D.deriv_estimate hc
  filter_upwards [ball_mem_nhds x hδ, isOpen_ball.mem_nhds hx] with y hy hy'
  exact h x hxc y (ball_subset_closedBall hy') (by rwa [mem_ball, dist_eq_norm] at hy) t ht





private theorem hasDerivAt_alpha (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasDerivAt (α x) (f (α x t)) t :=
  (D.deriv x hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)









end LocalFlowData

/-- **Common local `C¹` flow** of a `C¹` vector field (all conclusions on one common box). -/
private theorem __p2m_sourceProof_ae570da671d32958 {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ V : Set F, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ W ∧ ∃ Φ : ℝ × F → F,
      (∀ z ∈ V, Φ (t₀, z) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        Φ (t, z) ∈ W ∧ HasDerivAt (fun τ => Φ (τ, z)) (f (Φ (t, z))) t) ∧
      ContDiffOn ℝ 1 Φ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, ∀ (σ : ℝ → F) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (f (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (fderiv ℝ (fun q => Φ (t, q)) z) z) ∧
      ContinuousOn (fun p : ℝ × F => fderiv ℝ (fun q => Φ (p.1, q)) p.2)
        (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, fderiv ℝ (fun q => Φ (t₀, q)) z = ContinuousLinearMap.id ℝ F) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : F,
        HasDerivAt (fun τ => fderiv ℝ (fun q => Φ (τ, q)) z h)
          (fderiv ℝ f (Φ (t, z)) (fderiv ℝ (fun q => Φ (t, q)) z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : F), fderiv ℝ Φ p (δ, h) = δ • f (Φ p) + fderiv ℝ (fun q => Φ (p.1, q)) p.2 h) := by
  obtain ⟨R, r, T, C, α, L', Y, D⟩ := exists_localFlowData hW hf hx₀ t₀
  have hx₀r : x₀ ∈ ball x₀ r := mem_ball_self D.hr
  have hrW : ball x₀ r ⊆ W := fun z hz =>
    D.hRW (closedBall_subset_closedBall D.hrR.le (ball_subset_closedBall hz))
  have ht₀c : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith [D.hT], by linarith [D.hT]⟩
  have hfd : ∀ z ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      fderiv ℝ (fun q => α q t) z = Y z t := fun z hz t ht => (D.hasFDerivAt_data hz ht).fderiv
  refine ⟨T, D.hT, ball x₀ r, isOpen_ball, hx₀r, hrW, fun p => α p.2 p.1,
    fun z hz => D.init z (ball_subset_closedBall hz), fun z hz t ht => ⟨D.mem_W
      (ball_subset_closedBall hz) (Ioo_subset_Icc_self ht),
      D.hasDerivAt_alpha (ball_subset_closedBall hz) ht⟩, D.contDiffOn_flow,
    fun z hz σ J hJ hJc ht₀ hσ0 hσ => D.eqOn_of_solution (ball_subset_closedBall hz) hJ hJc ht₀ hσ0 hσ,
    fun z hz t ht => ?_, ?_, fun z hz => ?_, fun z hz t ht h => ?_, fun p hp => ?_⟩
  · exact (D.hasFDerivAt_data hz (Ioo_subset_Icc_self ht)).differentiableAt.hasFDerivAt
  · refine (D.continuousOn_Y.mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)).congr
      fun p hp => hfd p.2 hp.2 p.1 (Ioo_subset_Icc_self hp.1)
  · show fderiv ℝ (fun q => α q t₀) z = _
    rw [hfd z hz t₀ ht₀c, D.Yinit z (ball_subset_closedBall hz)]
  · have hzc := ball_subset_closedBall hz
    have hY := ((D.Yderiv z hzc t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).clm_apply (hasDerivAt_const t h)
    have hev : (fun τ => fderiv ℝ (fun q => α q τ) z h) =ᶠ[𝓝 t] fun τ => Y z τ h := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      rw [hfd z hz τ (Ioo_subset_Icc_self hτ)]
    show HasDerivAt (fun τ => fderiv ℝ (fun q => α q τ) z h)
      (fderiv ℝ f (α z t) (fderiv ℝ (fun q => α q t) z h)) t
    rw [hfd z hz t (Ioo_subset_Icc_self ht)]
    refine (hY.congr_deriv ?_).congr_of_eventuallyEq hev
    simp
  · obtain ⟨t, z⟩ := p
    have hJ := D.hasFDerivAt_joint hp.1 hp.2
    refine ⟨hJ.differentiableAt.hasFDerivAt, fun δ h => ?_⟩
    rw [hJ.fderiv]
    show _ = δ • f (α z t) + fderiv ℝ (fun q => α q t) z h
    rw [hfd z hp.2 t (Ioo_subset_Icc_self hp.1)]
    simp

end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_ae570da671d32958) := @SingularityLab.Analysis.__p2m_sourceProof_ae570da671d32958
