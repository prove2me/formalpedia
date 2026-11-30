-- Prove2me | solution 1 for NullConeCap.uncut_cap_mass_recovery_of_uniform_tails
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:07:39.217909+00:00
-- url     : https://prove2.me/submissions/f1e926f5-a15c-463e-8973-6032a8a3a9b2

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem solution   {R ι Cycle H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] {F : Filter R} [F.NeBot]
    (cut : Finset Cycle → Finset ι) (support : R → Finset ι)
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (cut_mono : Monotone cut)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (zero_outside : ∀ r i, i ∉ support r → regulated r i = 0)
    (mass_defect : Tendsto (fun r =>
      ‖direct r‖ ^ 2 - ∑ i ∈ support r, ‖regulated r i‖ ^ 2) F (𝓝 0))
    (uniform_tail : ∀ ε : ℝ, 0 < ε → ∃ P : Finset Cycle,
      ∀ᶠ r in F, ∑ i ∈ (support r \ cut P), ‖regulated r i‖ ^ 2 ≤ ε) :
    Tendsto (fun P => ∑ i ∈ cut P, ‖column i‖ ^ 2) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  let q := fun r i => ‖regulated r i‖ ^ 2
  let mass := fun P : Finset Cycle => ∑ i ∈ cut P, ‖column i‖ ^ 2
  let tail := fun r P => ∑ i ∈ (support r \ cut P), q r i
  have split (r : R) (P : Finset Cycle) :
      (∑ i ∈ cut P, q r i) + tail r P = ∑ i ∈ support r, q r i := by
    have same : (∑ i ∈ (support r ∩ cut P), q r i) = ∑ i ∈ cut P, q r i := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro i hi hnot
      have hout : i ∉ support r := fun hs => hnot (Finset.mem_inter.mpr ⟨hs, hi⟩)
      simp [q, zero_outside r i hout]
    rw [← same]
    exact Finset.sum_inter_add_sum_sdiff (s := support r) (t := cut P) _
  have tailLimit (P : Finset Cycle) :
      Tendsto (fun r => tail r P) F (𝓝 (‖ψ‖ ^ 2 - mass P)) := by
    have cutLimit : Tendsto (fun r => ∑ i ∈ cut P, q r i) F (𝓝 (mass P)) := by
      exact tendsto_finsetSum _ (fun i _ => (column_limit i).norm.pow 2)
    have diffLimit := ((direct_limit.norm.pow 2).sub cutLimit).sub mass_defect
    simp only [sub_zero] at diffLimit
    have eqTail : (fun r => ‖direct r‖ ^ 2 - (∑ i ∈ cut P, q r i) -
        (‖direct r‖ ^ 2 - (∑ i ∈ support r, q r i))) = fun r => tail r P := by
      funext r
      linarith [split r P]
    rwa [eqTail] at diffLimit
  have nonnegative (P : Finset Cycle) : 0 ≤ ‖ψ‖ ^ 2 - mass P :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (tailLimit P) (Eventually.of_forall fun r =>
      Finset.sum_nonneg fun i _ => sq_nonneg ‖regulated r i‖)
  change Tendsto mass atTop (𝓝 (‖ψ‖ ^ 2))
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨P₀, uniform⟩ := uniform_tail (ε / 2) (by linarith)
  refine eventually_atTop.mpr ⟨P₀, ?_⟩
  intro P large
  have bound : ∀ᶠ r in F, tail r P ≤ ε / 2 := by
    filter_upwards [uniform] with r hr
    apply le_trans _ hr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hs, fun hc => hn (cut_mono large hc)⟩
    · intro i _ _
      exact sq_nonneg ‖regulated r i‖
  have lost := le_of_tendsto (tailLimit P) bound
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (nonnegative P)]
  linarith
