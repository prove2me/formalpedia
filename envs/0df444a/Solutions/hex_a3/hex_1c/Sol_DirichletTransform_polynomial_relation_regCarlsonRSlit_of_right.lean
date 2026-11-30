-- Prove2me | solution 1 for DirichletTransform.polynomial_relation_regCarlsonRSlit_of_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:15.888992+00:00
-- url     : https://prove2.me/submissions/294b4345-11bf-411a-9a9f-1a341e354522

module
public import Definitions.hex_c8.hex_f1.Def_Carlson_R_ContinuedRecurrence
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Theorems.hex_9f.hex_e0.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane
public import Theorems.hex_42.hex_4b.Thm_DirichletTransform_regCarlsonRSlit_eq_continued


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {κ : Type*} (s : Finset κ)
    (A : κ → MvPolynomial ι ℂ) (t : κ → ℂ) (b : κ → ι → ℂ)
    (h : ∀ (z : ι → ℂ) (hz : z ∈ carlsonRVariableDomain),
      ∑ j ∈ s, (A j).eval z * regCarlsonRContinued (t j) z hz (b j) = 0)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ j ∈ s, (A j).eval z * regCarlsonRSlit (t j) (b j) z = 0 := by
  have ha : AnalyticOnNhd ℂ (fun z =>
      ∑ j ∈ s, (A j).eval z * regCarlsonRSlit (t j) (b j) z) carlsonRSlitDomain := by
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact ((AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) (A j)) z trivial).mul
      (analyticOnNhd_regCarlsonRSlit (t j) (b j) z hz)
  apply eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane ha analyticOnNhd_const ?_ hz
  intro w hw
  change ∑ j ∈ s, (A j).eval w * regCarlsonRSlit (t j) (b j) w = 0
  simp_rw [regCarlsonRSlit_eq_continued _ _ hw]
  exact h w hw
end DirichletTransform
