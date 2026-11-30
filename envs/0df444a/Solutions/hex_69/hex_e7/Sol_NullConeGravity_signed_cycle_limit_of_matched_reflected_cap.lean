-- Prove2me | solution 1 for NullConeGravity.signed_cycle_limit_of_matched_reflected_cap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:23:07.601298+00:00
-- url     : https://prove2.me/submissions/8e1a96d2-65e2-41c4-9807-bb1c77ce729e

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open Filter Set
open scoped InnerProductSpace Topology BigOperators

theorem solution {ι Cycle H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (column : ι → H) (ψ : H) (X : H →L[ℂ] H)
    (orth : ∀ i j, i ≠ j → ⟪column i, column j⟫_ℂ = 0)
    (matched : ∀ i, ⟪column i, ψ⟫_ℂ = ⟪column i, column i⟫_ℂ)
    (complete_at_cap : ψ ∈ closure (↑(Submodule.span ℂ (range column)) : Set H)) :
    let cap := fun P => ∑ i ∈ cut P, column i
    (∀ P, ‖ψ - cap P‖ ^ 2 = ‖ψ‖ ^ 2 - ∑ i ∈ cut P, ‖column i‖ ^ 2) ∧
    Tendsto cap atTop (𝓝 ψ) ∧
    Tendsto (fun P => (⟪cap P, X (cap P)⟫_ℂ).re) atTop (𝓝 ((⟪ψ, X ψ⟫_ℂ).re)) := by
  classical
  let columnsSum := fun s : Finset ι => ∑ i ∈ s, column i
  have hself (s : Finset ι) (i : ι) (hi : i ∈ s) :
      ⟪column i, columnsSum s⟫_ℂ = ⟪column i, column i⟫_ℂ := by
    dsimp [columnsSum]
    rw [inner_sum]
    exact Finset.sum_eq_single_of_mem i hi (fun j _ hj => orth i j (Ne.symm hj))
  have hres (s : Finset ι) (i : ι) (hi : i ∈ s) :
      ⟪column i, ψ - columnsSum s⟫_ℂ = 0 := by
    rw [inner_sub_right, matched i, hself s i hi, sub_self]
  have hcolumnsSum_res (s : Finset ι) : ⟪columnsSum s, ψ - columnsSum s⟫_ℂ = 0 := by
    change ⟪∑ i ∈ s, column i, ψ - columnsSum s⟫_ℂ = 0
    rw [sum_inner]
    exact Finset.sum_eq_zero (fun i hi => hres s i hi)
  have hnorm (s : Finset ι) : ‖columnsSum s‖ ^ 2 = ∑ i ∈ s, ‖column i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪∑ i ∈ s, column i, columnsSum s⟫_ℂ).re = _
    rw [sum_inner, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i hi => by
      rw [hself s i hi]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (column i))
  let cap := fun P => columnsSum (cut P)
  have hdiff (P : Finset Cycle) :
      ‖ψ - cap P‖ ^ 2 = ‖ψ‖ ^ 2 - ∑ i ∈ cut P, ‖column i‖ ^ 2 := by
    have hp : ‖ψ‖ ^ 2 = ‖cap P‖ ^ 2 + ‖ψ - cap P‖ ^ 2 :=
      calc
        _ = ‖cap P + (ψ - cap P)‖ ^ 2 := by
          have e : cap P + (ψ - cap P) = ψ := by abel
          rw [e]
        _ = _ := by
          simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (𝕜 := ℂ) _ _ (hcolumnsSum_res (cut P))
    rw [← hnorm (cut P)]
    change ‖ψ - cap P‖ ^ 2 = ‖ψ‖ ^ 2 - ‖cap P‖ ^ 2
    linarith only [hp]
  have hsum : Tendsto cap atTop (𝓝 ψ) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨w, hw, hclose⟩ := Metric.mem_closure_iff.mp complete_at_cap ε hε
    obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
    refine ⟨d.support.image owner, fun P hP => ?_⟩
    have coverage : d.support ⊆ cut P := fun i hi =>
      (members P i).2 (hP (Finset.mem_image_of_mem owner hi))
    have hwzero : ⟪w, ψ - cap P⟫_ℂ = 0 := by
      rw [← hd]
      simp only [Finsupp.sum, sum_inner, inner_smul_left]
      exact Finset.sum_eq_zero (fun i hi => by rw [show
        ⟪column i, ψ - cap P⟫_ℂ = 0 from hres (cut P) i (coverage hi), mul_zero])
    have hcross : ⟪w - cap P, ψ - cap P⟫_ℂ = 0 := by
      rw [inner_sub_left, hwzero, hcolumnsSum_res (cut P), sub_zero]
    have hdifference : ‖w - ψ‖ ^ 2 = ‖w - cap P‖ ^ 2 + ‖ψ - cap P‖ ^ 2 := by
      rw [show w - ψ = (w - cap P) - (ψ - cap P) by abel,
        norm_sub_sq (𝕜 := ℂ), hcross]
      simp
    rw [dist_eq_norm] at hclose ⊢
    rw [norm_sub_rev (cap P) ψ]
    have hle : ‖ψ - cap P‖ ^ 2 ≤ ‖w - ψ‖ ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _) |>.trans_eq hdifference.symm
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle).trans_lt
      (by simpa only [norm_sub_rev w ψ] using hclose)
  have hacted : Tendsto (fun P => X (cap P)) atTop (𝓝 (X ψ)) :=
    (X.continuous.tendsto ψ).comp hsum
  exact ⟨hdiff, hsum, (Complex.continuous_re.tendsto _).comp (hsum.inner hacted)⟩
