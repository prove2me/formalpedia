-- Prove2me | solution 1 for DirichletTransform.exists_entire_regDirichletContinuation_of_contDiffNear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:48:09.183893+00:00
-- url     : https://prove2.me/submissions/4d57cd10-9824-4d34-8f1f-4fa088bd34c4

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Theorems.hex_f3.hex_6f.Thm_DirichletTransform_isOpen_dirichletConvergenceRegion
public import Theorems.hex_36.hex_b8.Thm_DirichletTransform_dirichletConvergenceRegion_mono
public import Theorems.hex_c5.hex_d0.Thm_DirichletTransform_eqOn_dirichletContinuation
public import Theorems.hex_41.hex_2c.Thm_DirichletTransform_exists_regDirichletContinuation_of_contDiffNear

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {f : (ι → ℝ) → ℂ} (hf : ∀ N, ContDiffNearStdSimplex N f) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ F Set.univ ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by
  choose Φ hΦ using fun N ↦
    exists_regDirichletContinuation_of_contDiffNear (N := N) (hf ((Fintype.card ι - 1) * N))
  have hexists (b : ι → ℂ) : ∃ N, b ∈ dirichletConvergenceRegion N := by
    choose n hn using fun i ↦ exists_nat_gt (-(b i).re)
    refine ⟨∑ i, n i, fun i ↦ ?_⟩
    have hni : (n i : ℝ) ≤ (∑ j, n j : ℕ) := by
      exact_mod_cast Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j))
        (Finset.mem_univ i)
    have hlt : -(n i : ℝ) < (b i).re := by linarith [hn i]
    linarith
  let order : (ι → ℂ) → ℕ := fun b ↦ Nat.find (hexists b)
  have horder (b : ι → ℂ) : b ∈ dirichletConvergenceRegion (order b) :=
    Nat.find_spec (hexists b)
  let F : (ι → ℂ) → ℂ := fun b ↦ Φ (order b) b
  refine ⟨F, ?_, ?_⟩
  · intro b _
    let N := order b
    have hbN : b ∈ dirichletConvergenceRegion N := horder b
    have hΦN : AnalyticAt ℂ (Φ N) b :=
      ((isOpen_dirichletConvergenceRegion N).analyticOn_iff_analyticOnNhd.mp
        (hΦ N).1) b hbN
    apply hΦN.congr
    filter_upwards [(isOpen_dirichletConvergenceRegion N).eventually_mem hbN] with x hxN
    let m := min N (order x)
    have hxm : x ∈ dirichletConvergenceRegion m := by
      change x ∈ dirichletConvergenceRegion (min N (order x))
      by_cases hle : N ≤ order x
      · rw [Nat.min_eq_left hle]
        exact hxN
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
        exact horder x
    have hΦN_m : AnalyticOn ℂ (Φ N) (dirichletConvergenceRegion m) :=
      (hΦ N).1.mono (dirichletConvergenceRegion_mono (Nat.min_le_left _ _))
    have hΦx_m : AnalyticOn ℂ (Φ (order x)) (dirichletConvergenceRegion m) :=
      (hΦ (order x)).1.mono
        (dirichletConvergenceRegion_mono (Nat.min_le_right _ _))
    have heq : Set.EqOn (Φ N) (Φ (order x))
        (dirichletConvergenceRegion m) := by
      apply eqOn_dirichletContinuation hΦN_m hΦx_m
      intro c hc
      exact (hΦ N).2 hc |>.trans ((hΦ (order x)).2 hc).symm
    exact heq hxm
  · intro b hb
    exact (hΦ (order b)).2 hb
end DirichletTransform
