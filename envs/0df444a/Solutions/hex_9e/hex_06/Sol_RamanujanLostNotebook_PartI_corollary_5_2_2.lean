-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_5_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:53.166526+00:00
-- url     : https://prove2.me/submissions/7bccd094-08df-4624-86e2-68a5a38078a2

import Definitions.hex_c0.hex_86.Def_RamanujanLostNotebook_PartI_ch05_ch05C
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_5_2_2`

Title: Cancellation of separated root-of-unity sums.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Corollary 5.2.2, p. 129, eq. (5.2.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
-- Extend the cyclic successor on {1,...,m} by the identity elsewhere.
private def c522Rot (m x : ℕ) : ℕ :=
  if x = m then 1 else if 1 ≤ x ∧ x < m then x + 1 else x

private theorem c522Rot_on {m x : ℕ} (hx : 1 ≤ x ∧ x ≤ m) :
    c522Rot m x = if x = m then 1 else x + 1 := by
  by_cases h : x = m
  · simp [c522Rot, h]
  · have hh : 1 ≤ x ∧ x < m := by omega
    simp [c522Rot, h, hh]

private theorem c522Rot_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (c522Rot m) := by
  intro x y h
  unfold c522Rot at h
  split_ifs at h <;> omega

private def c522Emb (m : ℕ) (hm : 0 < m) : ℕ ↪ ℕ :=
  ⟨c522Rot m, c522Rot_injective m hm⟩

private theorem c522Rot_bounds {m x : ℕ} (hx : 1 ≤ x ∧ x ≤ m) :
    1 ≤ c522Rot m x ∧ c522Rot m x ≤ m := by
  rw [c522Rot_on hx]
  split_ifs <;> omega

-- A directed cycle edge after rotation must already have been a cycle edge.
private theorem c522Rot_edge {m x y : ℕ} (hm : 1 < m)
    (hx : 1 ≤ x ∧ x ≤ m) (hy : 1 ≤ y ∧ y ≤ m) :
    (c522Rot m x + 1 = c522Rot m y ∨
      (c522Rot m x = m ∧ c522Rot m y = 1)) →
      (x + 1 = y ∨ (x = m ∧ y = 1)) := by
  rw [c522Rot_on hx, c522Rot_on hy]
  split_ifs <;> omega

private theorem c522_no_edge {m : ℕ} {s : Finset ℕ}
    (hsep : ch05Separated s) (hend : 1 ∉ s ∨ m ∉ s)
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) :
    ¬ (x + 1 = y ∨ (x = m ∧ y = 1)) := by
  intro h
  rcases h with h | ⟨hxm, hy1⟩
  · have hgap := hsep x hx y hy (by omega)
    omega
  · rw [hxm] at hx
    rw [hy1] at hy
    rcases hend with h | h
    · exact h hy
    · exact h hx

private theorem c522Rot_mem {m r : ℕ} (hm : 0 < m) (hm' : 1 < m)
    {s : Finset ℕ} (hs : s ∈ ch05C m r) :
    s.map (c522Emb m hm) ∈ ch05C m r := by
  classical
  simp only [ch05C, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
  obtain ⟨hsub, hcard, hsep, hend⟩ := hs
  have hbounds (x : ℕ) (hx : x ∈ s) : 1 ≤ x ∧ x ≤ m :=
    Finset.mem_Icc.mp (hsub hx)
  refine ⟨?_, (Finset.card_map _).trans hcard, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_Icc.mpr (c522Rot_bounds (hbounds x hx))
  · intro i hi j hj hij
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
    change c522Rot m x < c522Rot m y at hij
    change c522Rot m x + 2 ≤ c522Rot m y
    by_contra! hgap
    have he : c522Rot m x + 1 = c522Rot m y := by omega
    exact c522_no_edge hsep hend hx hy
      (c522Rot_edge hm' (hbounds x hx) (hbounds y hy) (Or.inl he))
  · by_cases h1 : 1 ∈ s.map (c522Emb m hm)
    · right
      intro hM
      obtain ⟨x, hx, hxm⟩ := Finset.mem_map.mp hM
      obtain ⟨y, hy, hy1⟩ := Finset.mem_map.mp h1
      change c522Rot m x = m at hxm
      change c522Rot m y = 1 at hy1
      exact c522_no_edge hsep hend hx hy
        (c522Rot_edge hm' (hbounds x hx) (hbounds y hy) (Or.inr ⟨hxm, hy1⟩))
    · exact Or.inl h1

private theorem c522Rot_pow {m x : ℕ} (q : ℂ) (hq : q ^ m = 1)
    (hx : 1 ≤ x ∧ x ≤ m) :
    q ^ c522Rot m x = q * q ^ x := by
  rw [c522Rot_on hx]
  by_cases h : x = m
  · rw [if_pos h, h, pow_one, hq, mul_one]
  · rw [if_neg h, pow_succ, mul_comm]

-- Work with products of powers, so a wrapped index contributes the same
-- multiplicative factor q as every non-wrapped index.
private theorem c522Rot_weight {m : ℕ} (hm : 0 < m) (q : ℂ)
    (hq : q ^ m = 1) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 m) :
    q ^ (∑ j ∈ s.map (c522Emb m hm), j) =
      q ^ s.card * q ^ (∑ j ∈ s, j) := by
  calc
    _ = ∏ j ∈ s.map (c522Emb m hm), q ^ j :=
      (Finset.prod_pow_eq_pow_sum _ (fun j => j) q).symm
    _ = ∏ j ∈ s, q ^ c522Rot m j := by
      rw [Finset.prod_map] <;> rfl
    _ = ∏ j ∈ s, (q * q ^ j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact c522Rot_pow q hq (Finset.mem_Icc.mp (hs hj))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m / 2)
    (q : ℂ) (hq : IsPrimitiveRoot q m) :
    (∑ s ∈ ch05C m r, q ^ (∑ j ∈ s, j)) = 0 := by
  classical
  have hm' : 1 < m := by omega
  have hrlt : r < m := by omega
  let e : ℕ ↪ ℕ := c522Emb m hm
  let E : Finset ℕ ↪ Finset ℕ := ⟨Finset.map e, Finset.map_injective e⟩
  -- An injective self-map of this finite family is surjective.
  have hmap : (ch05C m r).map E = ch05C m r := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
      exact c522Rot_mem hm hm' ht
    · simp only [Finset.card_map, le_refl]
  let S : ℂ := ∑ s ∈ ch05C m r, q ^ (∑ j ∈ s, j)
  have hrot : S = q ^ r * S := by
    calc
      S = ∑ s ∈ (ch05C m r).map E, q ^ (∑ j ∈ s, j) := by
        rw [hmap]
      _ = ∑ s ∈ ch05C m r, q ^ (∑ j ∈ s.map e, j) := by
        rw [Finset.sum_map] <;> rfl
      _ = ∑ s ∈ ch05C m r, (q ^ r * q ^ (∑ j ∈ s, j)) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hs' : s ⊆ Finset.Icc 1 m ∧ s.card = r ∧ ch05Separated s ∧
            (1 ∉ s ∨ m ∉ s) := by
          simpa only [ch05C, Finset.mem_filter, Finset.mem_powerset] using hs
        change q ^ (∑ j ∈ s.map (c522Emb m hm), j) = _
        rw [c522Rot_weight hm q hq.pow_eq_one s hs'.1, hs'.2.1]
      _ = q ^ r * S := by
        unfold S
        rw [Finset.mul_sum]
  have hqr : q ^ r ≠ 1 := hq.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hr) hrlt
  have hz : (1 - q ^ r) * S = 0 := by
    rw [sub_mul, one_mul, ← hrot, sub_self]
  change S = 0
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hqr))
