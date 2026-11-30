-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity.fjI_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:17:15.156949+00:00
-- url     : https://prove2.me/submissions/94b48ab3-222d-482c-9adb-4524c81da5ac

import Definitions.hex_8a.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealEmbeddingCharacters
import Definitions.hex_e4.hex_07.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSum
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Theorems.hex_b9.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_flow_mem_dom_iff
import Theorems.hex_49.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_FD_AdmissibleHermitianColumns_mat_flow
import Theorems.hex_36.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_eq
import Theorems.hex_1e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_mul
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity
open NumberField Complex MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs
  ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity ReciprocityTheory.ChartRestriction.G.FD.RealEmbeddingCharacters
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (la : Wt X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity
theorem _root_.solution (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P) {ξ : Fin r → E} (hξΛ : ξ ∈ X.Λ)
    (hξ : herm X.Gm ξ ξ = 0) (ν : X.Ψ → ℝ)
    (hν : ∀ p ∈ X.periods la, ∃ k : ℤ, 2 * ∑ τ, ν τ * p τ = k) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) (p : X.Ψ → ℝ) (hp : p ∈ X.periods la) (s : X.Ψ → ℝ) :
    fjI X ξ ν P x (p + s) = fjI X ξ ν P x s := by
  have hflow0 : X.flow ξ (fun _ => (0 : ℂ)) x = x := by
    funext τ
    change X.flowMat ξ τ 0 * mat x τ = x τ
    rw [flowMat_eq]
    simp only [mul_zero, neg_zero, zero_smul, add_zero, one_mul]
    rfl
  have hmaps : ∀ s : X.Ψ → ℝ, X.flow ξ (fun τ => (s τ : ℂ)) x ∈ X.dom := by
    intro s
    have h0 := (flow_mem_dom_iff (X := X) hξ x hx (fun _ => (0 : ℂ))).mp (by rw [hflow0]; exact hx)
    rw [flow_mem_dom_iff (X := X) hξ x hx]
    simpa using h0
  have hadd : X.flow ξ (fun τ => (((p + s) τ : ℝ) : ℂ)) x =
      X.flow ξ (cR X p) (X.flow ξ (fun τ => (s τ : ℂ)) x) := by
    funext τ
    change X.flowMat ξ τ _ * mat x τ = X.flowMat ξ τ _ * mat (X.flow ξ _ x) τ
    rw [mat_flow, ← mul_assoc, flowMat_mul (X := X) hξ]
    congr 2
    simp [cR]
  unfold fjI
  rw [hadd, sec_periodic (X := X) la P hP hξΛ hξ hp _ (hmaps s)]
  congr 1
  obtain ⟨k, hk⟩ := hν p hp
  have hsplit : ∑ τ, (ν τ : ℂ) * (((p + s) τ : ℝ) : ℂ) =
      ∑ τ, (ν τ : ℂ) * (p τ : ℂ) + ∑ τ, (ν τ : ℂ) * (s τ : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.add_apply]
    push_cast
    ring
  rw [hsplit, mul_add, Complex.exp_add]
  have hk' : cexp (-(4 * Real.pi * I) * ∑ τ, (ν τ : ℂ) * (p τ : ℂ)) = 1 := by
    have h1 : ∑ τ, (ν τ : ℂ) * (p τ : ℂ) = (k : ℂ) / 2 := by
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) hk
      push_cast at h2
      linear_combination h2 / 2
    rw [h1, show -(4 * (Real.pi : ℂ) * I) * ((k : ℂ) / 2) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  rw [hk', one_mul]
end ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity
