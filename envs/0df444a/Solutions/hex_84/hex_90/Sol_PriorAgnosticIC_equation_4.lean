-- Prove2me | solution 1 for PriorAgnosticIC.equation_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:35.943195+00:00
-- url     : https://prove2.me/submissions/2e82dab0-1ace-43a3-a3a7-c079178d8224

import Mathlib
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_04.hex_ab.Def_PriorAgnosticIC_uniformWindow


set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory ProbabilityTheory PriorAgnosticIC

private lemma window_sum {T s L : ℕ} (hs : 1 ≤ s) (ht : s + L - 1 ≤ T) (f : ℕ → ℝ) :
    ∑ t : Fin T, uniformWindow T s L t * f t.val =
      1 / (L : ℝ) * ∑ i ∈ Finset.range L, f (s - 1 + i) := by
  simp only [uniformWindow, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun t _ => t.val + 1 - s) ?_ ?_ ?_ ?_
  · intro t h
    simp only [Finset.mem_filter] at h
    exact Finset.mem_range.mpr (by omega)
  · intro t h u hu e
    simp only [Finset.mem_filter] at h hu
    omega
  · intro i h
    rw [Finset.mem_range] at h
    refine ⟨⟨s - 1 + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
  · intro t h
    simp only [Finset.mem_filter] at h
    rw [show s - 1 + (t.val + 1 - s) = t.val by omega]

private noncomputable def distSum (n i : ℕ) : ℝ :=
  n * ((n : ℝ) - 1) / 2 + (i : ℝ) * (i + 1 - (n : ℝ))

private lemma distances (n i : ℕ) (hi : i ≤ n) :
    ∑ j ∈ Finset.range n, |(i : ℝ) - j| = distSum n i := by
  induction n, hi using Nat.le_induction with
  | base =>
    have h : ∑ j ∈ Finset.range i, (j : ℝ) = (i : ℝ) * (i - 1 : ℝ) / 2 := by
      induction i with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc
      _ = ∑ j ∈ Finset.range i, ((i : ℝ) - j) := by
        refine Finset.sum_congr rfl fun j hj => abs_of_nonneg (sub_nonneg.mpr ?_)
        exact_mod_cast (Finset.mem_range.mp hj).le
      _ = _ := by rw [Finset.sum_sub_distrib, h]; simp [distSum]; ring

  | succ n hn ih =>
      rw [Finset.sum_range_succ, ih, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hn))]
      unfold distSum
      push_cast
      ring

private lemma totalDist (n : ℕ) :
    ∑ i ∈ Finset.range n, distSum n i = (n : ℝ) * (n ^ 2 - 1 : ℝ) / 3 := by
  have first (k : ℕ) : ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * (k - 1 : ℝ) / 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h (i : ℕ) : distSum (n + 1) i = distSum n i + ((n : ℝ) - i) := by
      unfold distSum; push_cast; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ih, first]
    simp [distSum]
    ring

theorem solution (T s L : ℕ) (hL : 1 ≤ L) (hs : 1 ≤ s) (hsT : s + L - 1 ≤ T) :
    psiMax (uniformWindow T s L) = ((L : ℝ) - 1) / 2 ∧
      phiD (uniformWindow T s L) = ((L : ℝ) ^ 2 - 1) / (3 * (L : ℝ)) ∧
      W2 (uniformWindow T s L) = 1 / (L : ℝ) := by
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  let D := uniformWindow T s L
  let P := fun n : ℕ => ∑ t : Fin T, D t * |(n : ℝ) - t.val|
  have ev (i : ℕ) (hi : i < L) : P (s - 1 + i) = 1 / (L : ℝ) * distSum L i := by
    unfold P D
    rw [window_sum hs hsT (fun n => |((s - 1 + i : ℕ) : ℝ) - n|), ← distances L i hi.le]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
  have he (t : Fin T) (ht : D t ≠ 0) : s ≤ t.val + 1 ∧ t.val + 1 ≤ s + L - 1 := by
    unfold D uniformWindow at ht
    split at ht
    · assumption
    · contradiction
  refine ⟨?_, ?_, ?_⟩
  · let t₀ : Fin T := ⟨s - 1, by omega⟩
    have hz : D t₀ ≠ 0 := by
      unfold D uniformWindow
      rw [if_pos (by dsimp [t₀]; omega)]
      positivity
    have ht : t₀ ∈ supportHull D := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨t₀, le_rfl, hz⟩, t₀, le_rfl, hz⟩
    change psiMax D = _
    rw [psiMax, dif_pos (show (supportHull D).Nonempty from ⟨t₀, ht⟩)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t ht => ?_
      obtain ⟨_, ⟨x, hx, ex⟩, y, hy, ey⟩ := Finset.mem_filter.mp ht
      have h₁ := he x ex
      have h₂ := he y ey
      let i := t.val + 1 - s
      have hi : i < L := by dsimp [i]; omega
      change P t.val ≤ _
      rw [show t.val = s - 1 + i by dsimp [i]; omega, ev i hi]
      have hi' : (i : ℝ) + 1 ≤ L := by exact_mod_cast hi
      unfold distSum
      field_simp
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) i) (sub_nonpos.mpr hi')]
    · refine le_trans ?_ (Finset.le_sup' (f := psiD D) ht)
      change _ ≤ P (s - 1 + 0)
      rw [ev 0 hL]
      unfold distSum
      simp only [Nat.cast_zero]
      field_simp
      linarith
  · have hp : phiD D = ∑ t : Fin T, D t * P t.val := by
      unfold phiD P
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
    change phiD D = _
    rw [hp, window_sum hs hsT P]
    have hu : ∑ i ∈ Finset.range L, P (s - 1 + i) = 1 / (L : ℝ) * ∑ i ∈ Finset.range L, distSum L i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => ev i (Finset.mem_range.mp hi)
    rw [hu, totalDist]
    field_simp
  · have hn := window_sum hs hsT (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hn
    calc
      _ = ∑ t : Fin T, uniformWindow T s L t * (1 / (L : ℝ)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold uniformWindow
        split <;> simp [sq]
      _ = _ := by rw [← Finset.sum_mul, hn]; field_simp
