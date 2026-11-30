-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.base_grad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:23.826327+00:00
-- url     : https://prove2.me/submissions/b2e22759-8819-48ae-b146-c1065fc5acdf

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_32.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_patchmap
import Theorems.hex_92.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_gdiff
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_one_le_rW
import Theorems.hex_cd.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CWeight_isClosed_bdry_of_isSection
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution {M : FlagModel y Ψ N j} (BM : BaseMetric M n) {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) (pr : X → BM.Rb.X) (hp : HoloMap A BM.Rb.A pr) (i : Fin A.n) (x₀ : X)
    (hi : x₀ ∈ (A.chart i).source) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ᶠ u in nhds (A.chart i x₀), ∀ (l : Fin BM.q) (τ : Ψ) (a b : Fin N),
      pr ((A.chart i).symm u) ∈ BM.O l \ bdry BM.s →
      DifferentiableAt ℝ (fun y => BM.G l τ (pr ((A.chart i).symm y)) a b) u ∧
      ‖fderiv ℝ (fun y => BM.G l τ (pr ((A.chart i).symm y)) a b) u‖ ≤
        c₁ * rW BM.L BM.s (pr ((A.chart i).symm u)) ^ |BM.Cst| *
          Real.exp (rW BM.L BM.s (pr ((A.chart i).symm u)) / 2) := by
  obtain ⟨k, hk, hkb⟩ := BM.adapted.2.2.1 (pr x₀)
  set ψ := A.chart i with hψ
  set φ := BM.Bat.chart k with hφ
  set f : (Fin e → ℂ) → (Fin n → ℂ) := φ ∘ pr ∘ ψ.symm with hfdef
  have hf : AnalyticAt ℂ f (ψ x₀) := patchmap e n X BM.Rb.X A BM.Rb.A BM.Bat pr hp BM.adapted.1 i k x₀ hi hk
  have hu₀ : ψ x₀ ∈ ψ.target := ψ.map_source hi
  have hsx : ψ.symm (ψ x₀) = x₀ := ψ.left_inv hi
  have hf0 : f (ψ x₀) ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
    simpa only [hfdef, Function.comp, hsx] using hkb
  have hfc : ContinuousAt f (ψ x₀) := hf.continuousAt
  have hfd : ContDiffAt ℝ 2 f (ψ x₀) := (hf.contDiffAt (n := 2)).restrict_scalars ℝ
  have hfdc : ContinuousAt (fderiv ℝ f) (ψ x₀) := hfd.fderiv_right (m := 1) (by norm_num) |>.continuousAt
  have hprc : ContinuousAt (fun u => pr (ψ.symm u)) (ψ x₀) :=
    hp.1.continuousAt.comp (ψ.continuousAt_symm hu₀)
  have e1 : ∀ᶠ u in nhds (ψ x₀), u ∈ ψ.target := ψ.open_target.mem_nhds hu₀
  have e2 : ∀ᶠ u in nhds (ψ x₀), pr (ψ.symm u) ∈ φ.source :=
    hprc.eventually_mem (φ.open_source.mem_nhds (by simpa only [hsx] using hk))
  have e3 : ∀ᶠ u in nhds (ψ x₀), f u ∈ Metric.ball (0 : Fin n → ℂ) (3 / 2) :=
    hfc.eventually_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hf0))
  have e4 : ∀ᶠ u in nhds (ψ x₀), ‖fderiv ℝ f u‖ < ‖fderiv ℝ f (ψ x₀)‖ + 1 :=
    hfdc.norm.eventually_lt continuousAt_const (by linarith)
  have e5 : ∀ᶠ u in nhds (ψ x₀), DifferentiableAt ℝ f u :=
    hf.eventually_analyticAt.mono fun u hu => hu.differentiableAt.restrictScalars ℝ
  refine ⟨|BM.Cst| * (‖fderiv ℝ f (ψ x₀)‖ + 1), by positivity, ?_⟩
  have e12 := e1.and e2
  filter_upwards [e12.eventually_nhds, e12, e3, e4, e5] with u hnear hu hball hfb hdf l τ a b hz
  have hsymw : φ.symm (f u) = pr (ψ.symm u) := φ.left_inv hu.2
  have hw : f u ∈ φ.target := φ.map_source hu.2
  have hOo : IsOpen (BM.O l \ bdry BM.s) :=
    (BM.O_open l).sdiff (GlobalTheory.CompanionTheory.Ar.PB.CWeight.isClosed_bdry_of_isSection n BM.Rb.X BM.Rb.A BM.L BM.s BM.sec)
  have hz' : φ.symm (f u) ∈ BM.O l \ bdry BM.s := by rw [hsymw]; exact hz
  have hre := gdiff n BM.Rb.X BM.Rb.A BM.Bat BM.adapted.1 _ hOo _ (BM.G_smooth l τ a b).1 k (f u) hw hz'
  have him := gdiff n BM.Rb.X BM.Rb.A BM.Bat BM.adapted.1 _ hOo _ (BM.G_smooth l τ a b).2 k (f u) hw hz'
  set h : (Fin n → ℂ) → ℂ := fun w' => BM.G l τ (φ.symm w') a b with hh
  have hhd : DifferentiableAt ℝ h (f u) := by
    have e : h = fun w' => (((BM.G l τ (φ.symm w') a b).re : ℝ) : ℂ) + (((BM.G l τ (φ.symm w') a b).im : ℝ) : ℂ) * Complex.I := by
      funext w'
      exact (Complex.re_add_im _).symm
    rw [e]
    exact ((Complex.ofRealCLM.differentiableAt.comp _ hre).add
      ((Complex.ofRealCLM.differentiableAt.comp _ him).mul_const _))
  have heq : (fun y => BM.G l τ (pr (ψ.symm y)) a b) =ᶠ[nhds u] h ∘ f := by
    filter_upwards [hnear] with y hy
    show BM.G l τ (pr (ψ.symm y)) a b = BM.G l τ (φ.symm (φ (pr (ψ.symm y)))) a b
    rw [φ.left_inv hy.2]
  have hcomp : HasFDerivAt (h ∘ f) ((fderiv ℝ h (f u)).comp (fderiv ℝ f u)) u :=
    hhd.hasFDerivAt.comp u hdf.hasFDerivAt
  refine ⟨(hcomp.differentiableAt).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.fderiv_eq, hcomp.fderiv]
  set r := rW BM.L BM.s (pr (ψ.symm u)) with hr
  have hr1 : 1 ≤ r := one_le_rW BM _
  have hg : ‖fderiv ℝ h (f u)‖ ≤ BM.Cst * r ^ BM.Cst * Real.exp (r / 2) := by
    have := BM.grad l τ a b k (f u) hball hz'
    rw [← hφ, hsymw] at this
    exact this
  have hpow : r ^ BM.Cst ≤ r ^ |BM.Cst| := Real.rpow_le_rpow_of_exponent_le hr1 (le_abs_self _)
  have hr0 : 0 < r := by linarith
  have hg' : ‖fderiv ℝ h (f u)‖ ≤ |BM.Cst| * r ^ |BM.Cst| * Real.exp (r / 2) := by
    refine hg.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul (le_abs_self _) hpow (Real.rpow_nonneg hr0.le _) (abs_nonneg _)
  calc ‖(fderiv ℝ h (f u)).comp (fderiv ℝ f u)‖ ≤ ‖fderiv ℝ h (f u)‖ * ‖fderiv ℝ f u‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (|BM.Cst| * r ^ |BM.Cst| * Real.exp (r / 2)) * (‖fderiv ℝ f (ψ x₀)‖ + 1) :=
        mul_le_mul hg' hfb.le (norm_nonneg _) (by positivity)
    _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
