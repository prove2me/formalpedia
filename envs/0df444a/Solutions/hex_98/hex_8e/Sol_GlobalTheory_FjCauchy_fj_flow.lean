-- Prove2me | solution 1 for GlobalTheory.FjCauchy.fj_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:03:40.952914+00:00
-- url     : https://prove2.me/submissions/80b365c6-6397-4999-be4e-6ae68cb5c823

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_c2.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HolomorphicPeriodicityExtension
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a0.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspCoefficientFlow
import Definitions.hex_55.hex_fd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FjFlow
import Definitions.hex_f0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FjCauchyBound
import Theorems.hex_d2.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_admissibleImaginary_open_convex
import Theorems.hex_b9.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_flow_mem_dom_iff
import Theorems.hex_69.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_FD_CuspCoefficientFlow_fj_diffOn
import Theorems.hex_e8.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_fj_flow_real
import Theorems.hex_74.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_flow_real
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.FjCauchy
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
open NumberField Complex Filter Topology in
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) in
private theorem differentiable_flow_affine_line (ξ : Fin r → E) (x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r)
    (a b : X.Ψ → ℂ) :
    Differentiable ℂ (fun t : ℂ ↦ X.flow ξ (fun τ ↦ a τ + t * b τ) x) := by
  unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.flow _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.flowMat _root_.ReciprocityTheory.ChartRestriction.G.FD.mat
  refine differentiable_pi.2 fun τ ↦ ?_
  refine differentiable_pi.2 fun i ↦ ?_
  refine differentiable_pi.2 fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  fun_prop
end GlobalTheory.FjCauchy
namespace GlobalTheory
end GlobalTheory
end

set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.FjCauchy
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
open NumberField Complex Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r)
namespace GlobalTheory.FjCauchy
namespace _root_.GlobalTheory.FjCauchy
theorem _root_.solution {la : _root_.ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r} {P : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r → ℂ}
    (hP : X.IsBddSec la P) {ξ : Fin r → E}
    (hξ : X.IsIso ξ) (ν : X.Ψ → ℝ) {x : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r} (hx : x ∈ X.dom) (s : X.Ψ → ℂ)
    (hs : X.flow ξ s x ∈ X.dom) :
    X.fj la ξ ν P (X.flow ξ s x) =
      cexp (4 * Real.pi * I * ∑ τ, (ν τ : ℂ) * s τ) * X.fj la ξ ν P x := by
  have hP' : X.IsSec la P ∧ ∃ C, ∀ y ∈ X.dom, X.pnorm la P y ≤ C := hP
  obtain ⟨hsec, hbdd⟩ := hP'
  have hGξ := hξ.2.1
  obtain ⟨W, hWdef⟩ : ∃ W : Set ℂ,
      W = {t | X.flow ξ (fun τ ↦ ((s τ).re : ℂ) + t * (s τ).im) x ∈ X.dom} := ⟨_, rfl⟩
  have hW : W = (fun t : ℂ ↦ fun τ : X.Ψ ↦ t.im * (s τ).im) ⁻¹' _root_.ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns.admissibleImaginary X ξ x := by
    ext t
    rw [hWdef, Set.mem_setOf_eq, Set.mem_preimage, _root_.ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns.flow_mem_dom_iff X hGξ x hx]
    have him : (fun τ ↦ (((s τ).re : ℂ) + t * (s τ).im).im) = fun τ ↦ t.im * (s τ).im := by
      funext τ
      simp
    rw [him]
  have hlin : IsLinearMap ℝ (fun t : ℂ ↦ fun τ : X.Ψ ↦ t.im * (s τ).im) :=
    ⟨fun u v ↦ by funext τ; simp [add_mul], fun c u ↦ by funext τ; simp [mul_assoc]⟩
  have hcont : Continuous (fun t : ℂ ↦ fun τ : X.Ψ ↦ t.im * (s τ).im) := by fun_prop
  obtain ⟨hopen, hconv⟩ := _root_.ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns.admissibleImaginary_open_convex X (ξ := ξ) x hx
  have hWo : IsOpen W := hW ▸ hopen.preimage hcont
  have hWc : IsPreconnected W := hW ▸ (hconv.is_linear_preimage hlin).isPreconnected
  have hreal : ∀ a : ℝ, (fun τ ↦ ((s τ).re : ℂ) + (a : ℂ) * (s τ).im) =
      fun τ ↦ (((s τ).re + a * (s τ).im : ℝ) : ℂ) := by
    intro a
    funext τ
    push_cast
    ring
  have h0W : (0 : ℂ) ∈ W := by
    rw [hWdef, Set.mem_setOf_eq, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hreal]
    exact (_root_.ReciprocityTheory.ChartRestriction.G.FD.FlowCoefficientBounds.flow_real X hξ hx _ la).1
  have hline : ∀ τ, ((s τ).re : ℂ) + I * (s τ).im = s τ := by
    intro τ
    rw [mul_comm]
    exact Complex.re_add_im (s τ)
  have hIW : I ∈ W := by
    rw [hWdef, Set.mem_setOf_eq]
    simp only [hline]
    exact hs
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun t ↦
      X.fj la ξ ν P (X.flow ξ (fun τ ↦ ((s τ).re : ℂ) + t * (s τ).im) x) -
        cexp (4 * Real.pi * I * ∑ τ, (ν τ : ℂ) * (((s τ).re : ℂ) + t * (s τ).im)) *
          X.fj la ξ ν P x := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g W := by
    rw [hg]
    apply DifferentiableOn.sub
    · refine (_root_.ReciprocityTheory.ChartRestriction.G.FD.CuspCoefficientFlow.fj_diffOn X la P hP hξ ν).comp
        (differentiable_flow_affine_line X ξ x _ _).differentiableOn ?_
      intro t ht
      rw [hWdef] at ht
      exact ht
    · apply DifferentiableOn.mul_const
      apply Differentiable.differentiableOn
      fun_prop
  have hg0 : ∀ a : ℝ, g a = 0 := by
    intro a
    have h := _root_.ReciprocityTheory.ChartRestriction.G.FD.Data.fj_flow_real X la ξ hξ ν P hsec hbdd x hx
      (fun τ ↦ (s τ).re + a * (s τ).im)
    push_cast at h
    rw [hg]
    simp only
    rw [h, sub_self]
  have hto : Tendsto (fun a : ℝ ↦ (a : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simpa using ha
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), g t = 0 := hto.frequently (Frequently.of_forall hg0)
  have hgI := (hgd.analyticOnNhd hWo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hWc h0W hfreq hIW
  rw [hg] at hgI
  simp only [hline, Pi.zero_apply, sub_eq_zero] at hgI
  exact hgI
end _root_.GlobalTheory.FjCauchy
end GlobalTheory.FjCauchy
