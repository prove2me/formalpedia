-- Prove2me | solution 1 for ConstRegretMatch.Upper.eq_19_hstar_subadd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:43:32.490593+00:00
-- url     : https://prove2.me/submissions/924ce128-6107-4c17-a107-e817a6228a9a

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

open ConstRegretMatch.Upper

namespace HstarCore


variable {n d : ℕ}

/-- The objective of (7) at `y`. -/
noncomputable def val (N : MatchingNetwork n d) (s : Fin n → ℝ) (θ : Fin n → ℝ)
    (u : Fin n → ℕ) (y : Fin d → ℕ) : ℝ :=
  ∑ i ∈ Qzero s, θ i * ((u i : ℝ) - ∑ m, N.M i m * (y m : ℝ))

lemma val_zero (N : MatchingNetwork n d) (s θ : Fin n → ℝ) (u : Fin n → ℕ) :
    val N s θ u 0 = ∑ i ∈ Qzero s, θ i * (u i : ℝ) := by
  simp [val]

lemma le_sum_of_feasible (N : MatchingNetwork n d) (u : Fin n → ℕ) (y : Fin d → ℕ)
    (hy : StaticFeasible N u y) (m : Fin d) : y m ≤ ∑ i, u i := by
  obtain ⟨i, hi⟩ : (N.A m).Nonempty := by
    have := N.two_le_card m
    rw [← Finset.card_pos]; omega
  have h1 : y m ≤ ∑ m', N.inc i m' * y m' := by
    have : N.inc i m * y m ≤ ∑ m', N.inc i m' * y m' :=
      Finset.single_le_sum (f := fun m' => N.inc i m' * y m') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ m)
    simpa [MatchingNetwork.inc, hi] using this
  calc y m ≤ u i := h1.trans (hy i)
    _ ≤ ∑ i, u i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma hstar_le (N : MatchingNetwork n d) (z : Fin d → ℝ) (s θ : Fin n → ℝ) (u : Fin n → ℕ)
    (y : Fin d → ℕ) (hy : StaticFeasible N u y) (hy0 : ∀ m ∈ Mzero z, y m = 0) :
    hstar N z s θ u ≤ val N s θ u y := by
  unfold hstar
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_image]
  refine ⟨y, ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hy, hy0⟩
  rw [Fintype.mem_piFinset]
  intro m
  rw [Finset.mem_range]
  have := le_sum_of_feasible N u y hy m
  omega

lemma hstar_eq_val (N : MatchingNetwork n d) (z : Fin d → ℝ) (s θ : Fin n → ℝ)
    (u : Fin n → ℕ) :
    ∃ y, StaticFeasible N u y ∧ (∀ m ∈ Mzero z, y m = 0) ∧ hstar N z s θ u = val N s θ u y := by
  have hmem := Finset.min'_mem (insert (∑ i ∈ Qzero s, θ i * (u i : ℝ))
    (((Fintype.piFinset (fun _ : Fin d => Finset.range (∑ i, u i + 1))).filter
        (fun y => StaticFeasible N u y ∧ ∀ m ∈ Mzero z, y m = 0)).image
      (fun y => ∑ i ∈ Qzero s, θ i * ((u i : ℝ) - ∑ m, N.M i m * (y m : ℝ)))))
    (Finset.insert_nonempty _ _)
  change hstar N z s θ u ∈ _ at hmem
  rw [Finset.mem_insert, Finset.mem_image] at hmem
  rcases hmem with h | ⟨y, hy, hval⟩
  · refine ⟨0, fun i => by simp, fun m _ => rfl, ?_⟩
    rw [h, val_zero]
  · rw [Finset.mem_filter] at hy
    exact ⟨y, hy.2.1, hy.2.2, hval.symm⟩

lemma le_hstar (N : MatchingNetwork n d) (z : Fin d → ℝ) (s θ : Fin n → ℝ) (u : Fin n → ℕ)
    (c : ℝ) (h : ∀ y, StaticFeasible N u y → (∀ m ∈ Mzero z, y m = 0) → c ≤ val N s θ u y) :
    c ≤ hstar N z s θ u := by
  obtain ⟨y, hy, hy0, he⟩ := hstar_eq_val N z s θ u
  rw [he]; exact h y hy hy0

/-- With a dual `θ`, the objective is `∑_{Q0} θ u - r · y`. -/
lemma val_eq (N : MatchingNetwork n d) (r : Fin d → ℝ) (z : Fin d → ℝ) (s θ : Fin n → ℝ)
    (hθ : IsSPPDual N r z s θ) (u : Fin n → ℕ) (y : Fin d → ℕ)
    (hy0 : ∀ m ∈ Mzero z, y m = 0) :
    val N s θ u y = ∑ i ∈ Qzero s, θ i * (u i : ℝ) - ∑ m, r m * (y m : ℝ) := by
  unfold val
  have hsplit : ∀ i ∈ Qzero s, θ i * ((u i : ℝ) - ∑ m, N.M i m * (y m : ℝ)) =
      θ i * (u i : ℝ) - θ i * ∑ m, N.M i m * (y m : ℝ) := fun i _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  congr 1
  -- ∑_{Q0} θ_i (M y)_i = ∑_i θ_i (M y)_i = ∑_m y_m (θ·M_m) = r·y
  have hQ : ∑ i ∈ Qzero s, θ i * ∑ m, N.M i m * (y m : ℝ) =
      ∑ i, θ i * ∑ m, N.M i m * (y m : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < s j)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun j => 0 < s j), θ i * ∑ m, N.M i m * (y m : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hθ.1 i (by simpa [Qplus] using hi)]; ring
    rw [h1, zero_add]; rfl
  rw [hQ]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m ∈ Mzero z
  · rw [hy0 m hm]; simp
  · have hm' : m ∈ Mplus z := by simpa [Mzero, Mplus] using hm
    have := hθ.2 m hm'
    rw [← this, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring

end HstarCore

open HstarCore

theorem solution {n d : ℕ} (N : MatchingNetwork n d) (z : Fin d → ℝ) (s : Fin n → ℝ)
    (θ : Fin n → ℝ) (u v : Fin n → ℕ) :
    hstar N z s θ (u + v) ≤ hstar N z s θ u + hstar N z s θ v := by
  obtain ⟨y, hy, hy0, hu⟩ := hstar_eq_val N z s θ u
  obtain ⟨w, hw, hw0, hv⟩ := hstar_eq_val N z s θ v
  rw [hu, hv]
  have hf : StaticFeasible N (u + v) (y + w) := by
    intro i
    have := hy i; have := hw i
    simp only [Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
    omega
  have h0 : ∀ m ∈ Mzero z, (y + w) m = 0 := by
    intro m hm; simp [hy0 m hm, hw0 m hm]
  refine (hstar_le N z s θ (u + v) (y + w) hf h0).trans (le_of_eq ?_)
  unfold val
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

