-- Prove2me | solution 1 for DirichletTransform.exists_entire_joint_regDirichletContinuation_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:15:28.883822+00:00
-- url     : https://prove2.me/submissions/ad3636a8-686c-4574-899d-a81b184804e6

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
public import Theorems.hex_25.hex_54.Thm_DirichletTransform_exists_joint_regDirichletContinuation_kernel
public import Theorems.hex_36.hex_b8.Thm_DirichletTransform_dirichletConvergenceRegion_mono
public import Theorems.hex_c5.hex_d0.Thm_DirichletTransform_eqOn_dirichletContinuation
public import Theorems.hex_f3.hex_6f.Thm_DirichletTransform_isOpen_dirichletConvergenceRegion


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} (hU : IsOpen U)
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    ∃ F : ((ι → ℂ) × (κ → ℂ)) → ℂ,
      AnalyticOnNhd ℂ F (univ ×ˢ U) ∧
      ∀ z ∈ U, Set.EqOn (fun b => F (b, z))
        (fun b => regDirichletIntegral b (fun u => H (z, fun i => (u i : ℂ)))) mvBetaConvergent := by
  choose Φ hΦ using fun N => exists_joint_regDirichletContinuation_kernel N hU hWo hH hW
  have hexists (b : ι → ℂ) : ∃ N, b ∈ dirichletConvergenceRegion N := by
    choose n hn using fun i => exists_nat_gt (-(b i).re)
    refine ⟨∑ i, n i, fun i => ?_⟩
    have hni : (n i : ℝ) ≤ (∑ j, n j : ℕ) := by
      exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
    have hlt : -(n i : ℝ) < (b i).re := by linarith [hn i]
    linarith
  let order := fun b : ι → ℂ => Nat.find (hexists b)
  have horder (b : ι → ℂ) : b ∈ dirichletConvergenceRegion (order b) := Nat.find_spec (hexists b)
  have hslice (N : ℕ) {z : κ → ℂ} (hz : z ∈ U) :
      AnalyticOn ℂ (fun b => Φ N (b, z)) (dirichletConvergenceRegion N) := by
    intro b hb
    exact (((hΦ N).1 (b, z) ⟨hb, hz⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).analyticWithinAt
  let F := fun p : (ι → ℂ) × (κ → ℂ) => Φ (order p.1) p
  refine ⟨F, ?_, fun z hz b hb => (hΦ (order b)).2 z hz hb⟩
  intro p hp
  let N := order p.1
  have hpN : p ∈ dirichletConvergenceRegion N ×ˢ U := ⟨horder p.1, hp.2⟩
  apply ((hΦ N).1 p hpN).congr
  filter_upwards [((isOpen_dirichletConvergenceRegion N).prod hU).eventually_mem hpN] with q hq
  let m := min N (order q.1)
  have hqm : q.1 ∈ dirichletConvergenceRegion m := by
    change q.1 ∈ dirichletConvergenceRegion (min N (order q.1))
    by_cases hle : N ≤ order q.1
    · rw [Nat.min_eq_left hle]; exact hq.1
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact horder q.1
  have heq : Set.EqOn (fun b => Φ N (b, q.2))
      (fun b => Φ (order q.1) (b, q.2)) (dirichletConvergenceRegion m) := by
    apply eqOn_dirichletContinuation
      ((hslice N hq.2).mono (dirichletConvergenceRegion_mono (Nat.min_le_left _ _)))
      ((hslice (order q.1) hq.2).mono (dirichletConvergenceRegion_mono (Nat.min_le_right _ _)))
    intro b hb
    exact ((hΦ N).2 q.2 hq.2 hb).trans ((hΦ (order q.1)).2 q.2 hq.2 hb).symm
  exact heq hqm
end DirichletTransform
