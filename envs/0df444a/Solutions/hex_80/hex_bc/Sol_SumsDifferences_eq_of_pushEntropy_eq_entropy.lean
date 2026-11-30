-- Prove2me | solution 1 for SumsDifferences.eq_of_pushEntropy_eq_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:40.682484+00:00
-- url     : https://prove2.me/submissions/28cd7bf6-e7c0-462d-a8a6-db46b820a638

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {t : Finset ι} {ν : ι → ℝ}
    (hν : ∀ i ∈ t, 0 ≤ ν i) {ψ : ι → α} (heq : pushEntropy t ν ψ = entropy t ν) :
    ∀ i ∈ t, ∀ j ∈ t, ψ i = ψ j → 0 < ν i → 0 < ν j → i = j := by
  classical
  -- the pointwise inequality of `pushEntropy_le_entropy`, together with its inner
  -- fibrewise inequality
  have hstep : ∀ a : α, ∀ i ∈ t.filter (fun i => ψ i = a),
      -(ν i * Real.log (∑ j ∈ t.filter (fun i => ψ i = a), ν j)) ≤ Real.negMulLog (ν i) := by
    intro a i hi
    have hsub : t.filter (fun i => ψ i = a) ⊆ t := Finset.filter_subset _ _
    have hnn : ∀ j ∈ t.filter (fun i => ψ i = a), 0 ≤ ν j := fun j hj => hν j (hsub hj)
    have hle : ν i ≤ ∑ j ∈ t.filter (fun i => ψ i = a), ν j := Finset.single_le_sum hnn hi
    rcases eq_or_lt_of_le (hnn i hi) with h | h
    · simp [Real.negMulLog, ← h]
    · have hlog : Real.log (ν i) ≤ Real.log (∑ j ∈ t.filter (fun i => ψ i = a), ν j) :=
        Real.log_le_log h hle
      simp only [Real.negMulLog]
      nlinarith
  have hinner : ∀ a : α, Real.negMulLog (pushWeight t ν ψ a)
      = ∑ i ∈ t.filter (fun i => ψ i = a),
          -(ν i * Real.log (∑ j ∈ t.filter (fun i => ψ i = a), ν j)) := by
    intro a
    have : Real.negMulLog (pushWeight t ν ψ a)
        = -((∑ i ∈ t.filter (fun i => ψ i = a), ν i)
            * Real.log (∑ j ∈ t.filter (fun i => ψ i = a), ν j)) := by
      simp [pushWeight, Real.negMulLog]
    rw [this, Finset.sum_mul]
    simp
  have key : ∀ a ∈ t.image ψ, Real.negMulLog (pushWeight t ν ψ a)
      ≤ ∑ i ∈ t.filter (fun i => ψ i = a), Real.negMulLog (ν i) := by
    intro a _
    rw [hinner a]
    exact Finset.sum_le_sum (hstep a)
  have hfib : ∑ a ∈ t.image ψ, ∑ i ∈ t.filter (fun i => ψ i = a), Real.negMulLog (ν i)
      = entropy t ν :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem ψ hi) _
  have hsum : ∑ a ∈ t.image ψ, Real.negMulLog (pushWeight t ν ψ a)
      = ∑ a ∈ t.image ψ, ∑ i ∈ t.filter (fun i => ψ i = a), Real.negMulLog (ν i) := by
    rw [hfib]; exact heq
  have heach := (Finset.sum_eq_sum_iff_of_le key).mp hsum
  -- every positive atom in a fibre carries the whole mass of the fibre
  have hfull : ∀ i ∈ t, 0 < ν i → ν i = ∑ j ∈ t.filter (fun k => ψ k = ψ i), ν j := by
    intro i hi hpos
    set a := ψ i with ha
    have hamem : a ∈ t.image ψ := Finset.mem_image_of_mem ψ hi
    have hE := heach a hamem
    rw [hinner a] at hE
    have hpt := (Finset.sum_eq_sum_iff_of_le (hstep a)).mp hE
    have himem : i ∈ t.filter (fun k => ψ k = a) := Finset.mem_filter.mpr ⟨hi, rfl⟩
    have h0 := hpt i himem
    set S := ∑ j ∈ t.filter (fun k => ψ k = a), ν j with hS
    have hSpos : 0 < S := lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun j hj => hν j (Finset.filter_subset _ _ hj)) himem)
    have hlogeq : Real.log (ν i) = Real.log S := by
      simp only [Real.negMulLog] at h0
      have : ν i * Real.log S = ν i * Real.log (ν i) := by linarith
      exact (mul_left_cancel₀ (ne_of_gt hpos) this).symm
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr hSpos) hlogeq
    exact this
  intro i hi j hj hij hpi hpj
  by_contra hne
  have hfi := hfull i hi hpi
  have hsub : ({i, j} : Finset ι) ⊆ t.filter (fun k => ψ k = ψ i) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hi, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hj, hij.symm⟩
  have hpair : ν i + ν j ≤ ∑ k ∈ t.filter (fun k => ψ k = ψ i), ν k := by
    have h2 : ∑ k ∈ ({i, j} : Finset ι), ν k ≤ ∑ k ∈ t.filter (fun k => ψ k = ψ i), ν k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k hk _ => hν k (Finset.filter_subset _ _ hk))
    rwa [Finset.sum_pair hne] at h2
  linarith
end SumsDifferences
