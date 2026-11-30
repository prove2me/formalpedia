-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.low_guess_region_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:34.529151+00:00
-- url     : https://prove2.me/submissions/f5e602bd-0ccc-41ab-9b1e-a08315c4863d

import Theorems.hex_5f.hex_f7.Thm_ChenCapacityTerminals_Exact_Trace_low_guess_batch_regions

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- the remaining labels are exactly 2, …, 2P + 1 ...
    (∀ n, n ∈ C ↔ 2 ≤ n ∧ n < 2 * P + 2) ∧
    -- ... and at the incorrect guess U = 16 every Lemma 3.1 region has mass exactly 5/2 per member
    -- of J ∩ B, within the budget (U / η) |J ∩ B| at the conditioning rate η = 17/5
    ∀ J ⊆ C,
      2 * mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z) =
          5 * (J ∩ (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z).card ∧
        ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          16 / (17 / 5) * (J ∩ (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z).card := by
  intro e G C R
  have hC : ∀ n, n ∈ C ↔ 2 ≤ n ∧ n < 2 * P + 2 := by
    intro n
    simp only [C, G, mem_sdiff, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨v, rfl⟩, hn⟩
      rcases v with b | ⟨i, b⟩
      · exfalso; cases b
        · exact hn (Or.inl (by simp [e]))
        · exact hn (Or.inr (by simp [e]))
      · have := i.isLt
        simp only [e, Sum.elim_inr]
        split_ifs <;> omega
    · rintro ⟨h2, hlt⟩
      refine ⟨⟨Sum.inr (⟨(n - 2) / 2, by omega⟩, decide (n % 2 = 0)), ?_⟩, by omega⟩
      simp only [e, Sum.elim_inr]
      by_cases h : n % 2 = 0
      · simp only [h, decide_true, if_true]; omega
      · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega
  refine ⟨hC, ?_⟩
  intro J hJ
  have hreg : (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∀ m ∈ C, m / 2 = n / 2 → m ∈ J :=
    (Trace.low_guess_batch_regions O hO P z hz).1 J hJ
  rw [hreg]
  set B := C.filter fun n => ∀ m ∈ C, m / 2 = n / 2 → m ∈ J with hB
  have hBJ : J ∩ B = B := by
    apply inter_eq_right.mpr
    intro n hn
    rw [hB, mem_filter] at hn
    exact hn.2 n hn.1 rfl
  rw [hBJ]
  set bm : ℕ → ℕ := fun n => if n % 2 = 0 then 3 else 2 with hbm
  -- every fiber of B over the pair index is a whole pair
  have hfib : ∀ p ∈ B.image (fun n => n / 2), B.filter (fun n => n / 2 = p) = {2 * p, 2 * p + 1} := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    have hn' := hn
    rw [hB, mem_filter, hC] at hn'
    ext m
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, hm⟩; omega
    · intro hm
      have hmC : m ∈ C := by rw [hC]; omega
      refine ⟨?_, by omega⟩
      rw [hB, mem_filter]
      refine ⟨hmC, fun m' hm' hmm => hn'.2 m' hm' (by omega)⟩
  have hsum : ∀ (g : ℕ → ℕ), ∑ n ∈ B, g n = ∑ p ∈ B.image (fun n => n / 2), (g (2 * p) + g (2 * p + 1)) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n / 2) (t := B.image fun n => n / 2)
      (fun n hn => mem_image_of_mem _ hn)]
    apply sum_congr rfl
    intro p hp
    rw [hfib p hp, sum_pair (by omega)]
  have hmass : mass bm B = 5 * (B.image fun n => n / 2).card := by
    unfold mass
    rw [hsum bm]
    have : ∀ p ∈ B.image (fun n => n / 2), bm (2 * p) + bm (2 * p + 1) = 5 := by
      intro p _
      simp only [bm]
      rw [if_pos (by omega : 2 * p % 2 = 0), if_neg (by omega : (2 * p + 1) % 2 ≠ 0)]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have hcard : B.card = 2 * (B.image fun n => n / 2).card := by
    rw [card_eq_sum_ones, hsum (fun _ => 1), sum_const, smul_eq_mul, mul_comm]
  refine ⟨by rw [hmass, hcard]; ring, ?_⟩
  have h2 : (2 : ℝ) * (mass bm B : ℕ) = 5 * (B.card : ℝ) := by
    rw [hmass, hcard]; push_cast; ring
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have : (5 / 2 : ℝ) ≤ 16 / (17 / 5) := by norm_num
  nlinarith
