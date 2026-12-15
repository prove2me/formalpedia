-- Prove2me | solution 1 for Erdos128.Slab.pullback
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:49:32.061579+00:00
-- url     : https://prove2.me/submissions/396356a5-b36a-43de-ba08-906f27649065

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab
import Theorems.hex_f0.hex_f6.Thm_Erdos128_Slab_adj_cases

section
namespace Erdos128.Slab

open Finset

noncomputable section

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

theorem merged_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (i j : Fin 5) :
    0 ≤ merged (G := G) (c := c) x i j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}
theorem solution (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (i : Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ merged (G := G) (c := c) x i j) (hzs : ∑ j, z j = 1 / 2) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + B G c x := by
  set m := merged (G := G) (c := c) x i with hm
  set f := fold G c i with hf
  set y : V → ℝ := fun v => x v * z (f v) / m (f v) with hy
  have hy0 : ∀ v, 0 ≤ y v := fun v =>
    div_nonneg (mul_nonneg (hx0 v) (hz _).1) (merged_nonneg hx0 i _)
  have hyx : ∀ v, y v ≤ x v := by
    intro v
    rcases (merged_nonneg (G := G) (c := c) hx0 i (f v)).lt_or_eq with hpos | h0
    · rw [hy, div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (hz _).2 (hx0 v)
    · have h0' : m (f v) = 0 := h0.symm
      simp only [hy, h0', div_zero]; exact hx0 v
  -- fibre sums of `y` are `z`
  have hfib : ∀ a, ∑ v, (if f v = a then y v else 0) = z a := by
    intro a
    have : ∀ v, (if f v = a then y v else 0) = (if f v = a then x v else 0) * (z a / m a) := by
      intro v; split_ifs with h
      · simp only [hy, h]; ring
      · simp
    simp only [this, ← sum_mul]
    change m a * (z a / m a) = z a
    rcases (merged_nonneg (G := G) (c := c) hx0 i a).lt_or_eq with hpos | h0
    · rw [← mul_div_assoc]; exact mul_div_cancel_left₀ (z a) hpos.ne'
    · have : z a = 0 := le_antisymm (h0 ▸ (hz a).2) (hz a).1
      simp [this]
  -- rearranging sums along the fibres
  have hL : ∀ φ : Fin 5 → ℝ, ∑ v, y v * φ (f v) = ∑ a, φ a * z a := by
    intro φ
    have : ∀ v, y v * φ (f v) = ∑ a, if f v = a then y v * φ a else 0 := by
      intro v; rw [sum_ite_eq]; simp
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← hfib a, mul_sum]
    exact sum_congr rfl fun v _ => by split_ifs <;> ring
  refine ⟨y, fun v => ⟨hy0 v, hyx v⟩, ?_, ?_⟩
  · rw [← hzs]
    calc ∑ v, y v = ∑ v, ∑ a, (if f v = a then y v else 0) := by
          refine sum_congr rfl fun v _ => ?_; rw [sum_ite_eq]; simp
      _ = ∑ a, ∑ v, (if f v = a then y v else 0) := sum_comm
      _ = ∑ a, z a := sum_congr rfl fun a _ => hfib a
  · -- pointwise splitting of each edge term
    set g : Fin 5 → Fin 5 → ℝ := fun a b => if b = a + 1 ∨ a = b + 1 then 1 else 0 with hg
    have hpt : ∀ u v, (if G.Adj u v then y u * y v else 0) ≤
        y u * (y v * g (f u) (f v)) +
        (if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) +
        (if v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u then x v * x u else 0) := by
      intro u v
      have hg0 : 0 ≤ y u * (y v * g (f u) (f v)) :=
        mul_nonneg (hy0 u) (mul_nonneg (hy0 v) (by simp only [hg]; split_ifs <;> norm_num))
      have hb1 : 0 ≤ (if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) := by
        split_ifs <;> simp [mul_nonneg (hx0 u) (hx0 v)]
      have hb2 : 0 ≤ (if v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u then x v * x u else 0) := by
        split_ifs <;> simp [mul_nonneg (hx0 v) (hx0 u)]
      have hyy : y u * y v ≤ x u * x v :=
        mul_le_mul (hyx u) (hyx v) (hy0 v) (hx0 u)
      by_cases huv : G.Adj u v
      · rw [if_pos huv]
        rcases adj_cases hG hC i huv with h | h | h
        · have : g (f u) (f v) = 1 := by simp only [hg, hf]; rw [if_pos h]
          rw [this, mul_one]; linarith
        · rw [if_pos ⟨h.1, h.2, huv⟩]; linarith
        · rw [if_pos (show v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u from ⟨h.1, h.2, huv.symm⟩),
            mul_comm (x v)]; linarith
      · rw [if_neg huv]; linarith
    have hgood : ∑ u, ∑ v, y u * (y v * g (f u) (f v)) = 2 * e5 z := by
      have h1 : ∀ u, ∑ v, y u * (y v * g (f u) (f v)) = y u * ∑ b, g (f u) b * z b := by
        intro u; rw [← mul_sum, hL (fun b => g (f u) b)]
      simp only [h1]
      rw [hL (fun a => ∑ b, g a b * z b)]
      simp [e5, sum_five, hg]
      ring
    have hbad2 : ∑ u, ∑ v, (if v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u then x v * x u else 0) =
        B G c x := by
      rw [sum_comm]; rfl
    have hsum := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hpt u v
    simp only [sum_add_distrib] at hsum
    rw [hgood, hbad2] at hsum
    unfold edgeW
    have hB : (∑ u, ∑ v, if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) =
        B G c x := rfl
    rw [hB] at hsum
    linarith
