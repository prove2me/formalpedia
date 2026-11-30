-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.region_mass_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:21:49.533159+00:00
-- url     : https://prove2.me/submissions/c6607c32-0f07-410d-a45f-9789683782eb

import Theorems.hex_01.hex_c5.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_group_regions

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
    -- for every group J, the region B returned at U = 32 has indegree mass at most 5 per member
    -- of J ∩ B, within the Lemma 3.1 bound (U / η) |J ∩ B| at the conditioning rate η = 17/5
    ∀ J ⊆ C,
      ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          5 * (J ∩ (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z).card ∧
        ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          32 / (17 / 5) * (J ∩ (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z).card := by
  intro e G C R J hJ
  have hreg : (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∃ m ∈ J, n / 2 = m / 2 :=
    Trace.final_batch_group_regions O hO P z hz J hJ
  rw [hreg]
  set B := C.filter fun n => ∃ m ∈ J, n / 2 = m / 2 with hB
  have hJB : J ∩ B = J := by
    apply inter_eq_left.mpr
    intro m hm
    rw [hB, mem_filter]
    exact ⟨hJ hm, m, hm, rfl⟩
  rw [hJB]
  set bm : ℕ → ℕ := fun n => if n % 2 = 0 then 3 else 2 with hbm
  have hmass : mass bm B ≤ 5 * J.card := by
    unfold mass
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n / 2) (t := B.image fun n => n / 2)
      (fun n hn => mem_image_of_mem _ hn)]
    have hfib : ∀ p ∈ B.image (fun n => n / 2),
        ∑ n ∈ B with n / 2 = p, bm n ≤ 5 := by
      intro p _
      have hsub : (B.filter fun n => n / 2 = p) ⊆ {2 * p, 2 * p + 1} := by
        intro n hn
        rw [mem_filter] at hn
        rw [mem_insert, mem_singleton]
        omega
      calc ∑ n ∈ B with n / 2 = p, bm n ≤ ∑ n ∈ ({2 * p, 2 * p + 1} : Finset ℕ), bm n :=
            sum_le_sum_of_subset hsub
        _ = 5 := by
          rw [sum_pair (by omega)]
          simp only [bm]
          have h1 : 2 * p % 2 = 0 := by omega
          have h2 : (2 * p + 1) % 2 ≠ 0 := by omega
          rw [if_pos h1, if_neg h2]
    have himg : (B.image fun n => n / 2) ⊆ J.image fun n => n / 2 := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
      rw [hB, mem_filter] at hn
      obtain ⟨m, hm, hnm⟩ := hn.2
      exact mem_image.mpr ⟨m, hm, hnm.symm⟩
    calc ∑ p ∈ B.image (fun n => n / 2), ∑ n ∈ B with n / 2 = p, bm n
        ≤ ∑ _p ∈ B.image (fun n => n / 2), 5 := sum_le_sum hfib
      _ = 5 * (B.image fun n => n / 2).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 5 * J.card := by
          have := (card_le_card himg).trans card_image_le
          omega
  have hR : ((mass bm B : ℕ) : ℝ) ≤ 5 * (J.card : ℝ) := by exact_mod_cast hmass
  refine ⟨hR, ?_⟩
  have : (5 : ℝ) * J.card ≤ 32 / (17 / 5) * J.card := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    norm_num
  linarith
