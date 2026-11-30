-- Prove2me | solution 1 for LefebvreVariations.caccettaHaggkvist_semicomplete
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T17:31:18.179856+00:00
-- url     : https://prove2.me/submissions/b973ff20-faf5-4cbe-a2be-8cfd3d651605

import Mathlib
import Definitions.hex_a7.hex_80.Def_TenChallenges_CaccettaHaggkvist

set_option autoImplicit false

namespace CHAux

open Finset Classical

variable {V : Type} [Fintype V] (G : Digraph V)

/-- The out-degree, as the cardinality of a finset. -/
noncomputable def od (v : V) : ℕ := (univ.filter (fun w => G.Adj v w)).card

theorem outDegree_eq (v : V) : G.outDegree v = od G v := by
  unfold Digraph.outDegree od
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- A digon is a directed cycle of length 2. -/
theorem cycle_two (hloop : ∀ v, ¬ G.Adj v v) {u v : V} (h1 : G.Adj u v) (h2 : G.Adj v u) :
    G.HasCycleOfLength 2 := by
  have huv : u ≠ v := by
    rintro rfl
    exact hloop _ h1
  refine ⟨![u, v], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    rw [finRotate_succ_apply]
    fin_cases i
    · simpa using h1
    · simpa using h2

/-- A directed triangle is a directed cycle of length 3. -/
theorem cycle_three (hloop : ∀ v, ¬ G.Adj v v) {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c a) : G.HasCycleOfLength 3 := by
  have hab : a ≠ b := by
    rintro rfl
    exact hloop _ h1
  have hbc : b ≠ c := by
    rintro rfl
    exact hloop _ h2
  have hca : c ≠ a := by
    rintro rfl
    exact hloop _ h3
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    rw [finRotate_succ_apply]
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- Without digons, counting arcs gives `2 r < n`. -/
theorem two_mul_lt [Nonempty V] (r : ℕ) (hnd : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hdeg : ∀ v, r ≤ od G v) : 2 * r < Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hl : ∀ v, ¬ G.Adj v v := fun v h => hnd v v h h
  let A : Finset (V × V) := univ.filter (fun p => G.Adj p.1 p.2)
  have hAsum : A.card = ∑ v : V, od G v := by
    rw [show A.card = _ from card_filter _ _, Fintype.sum_prod_type]
    refine sum_congr rfl (fun v _ => ?_)
    exact (card_filter _ _).symm
  have hA : Fintype.card V * r ≤ A.card := by
    rw [hAsum]
    calc Fintype.card V * r = ∑ _v : V, r := by simp
      _ ≤ ∑ v, od G v := sum_le_sum (fun v _ => hdeg v)
  let B : Finset (V × V) := A.image Prod.swap
  have hB : B.card = A.card := card_image_of_injective _ Prod.swap_injective
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q, hqA, rfl⟩ := mem_image.mp hq
    have hp' : G.Adj q.2 q.1 := by simpa [A] using hp
    have hq' : G.Adj q.1 q.2 := by simpa [A] using hqA
    exact hnd _ _ hq' hp'
  have hsub : A ∪ B ⊆ (univ : Finset V).offDiag := by
    intro p hp
    rw [mem_offDiag]
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    intro h
    rcases mem_union.mp hp with hp | hp
    · have hp' : G.Adj p.1 p.2 := by simpa [A] using hp
      rw [h] at hp'
      exact hl _ hp'
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have hq' : G.Adj q.1 q.2 := by simpa [A] using hq
      have h' : q.2 = q.1 := h
      rw [h'] at hq'
      exact hl _ hq'
  have hcard : (A ∪ B).card ≤ Fintype.card V * Fintype.card V - Fintype.card V := by
    have := card_le_card hsub
    rwa [offDiag_card, card_univ] at this
  have hu : (A ∪ B).card = 2 * A.card := by
    rw [card_union_of_disjoint hdisj, hB]
    ring
  have h : Fintype.card V * (2 * r) ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.mul_sub_one]
    calc Fintype.card V * (2 * r) = 2 * (Fintype.card V * r) := by ring
      _ ≤ 2 * A.card := by omega
      _ = (A ∪ B).card := hu.symm
      _ ≤ _ := hcard
  have := Nat.le_of_mul_le_mul_left h hn
  omega

/-- A semicomplete digraph without digons in which every vertex has an out-neighbour
contains a directed triangle. -/
theorem exists_triangle [Nonempty V] (hnd : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hsemi : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) (hpos : ∀ v, 0 < od G v) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  have hl : ∀ v, ¬ G.Adj v v := fun v h => hnd v v h h
  obtain ⟨v, -, hv⟩ := exists_min_image univ (od G) univ_nonempty
  obtain ⟨w, hw⟩ := card_pos.mp (hpos v)
  have hvw : G.Adj v w := (mem_filter.mp hw).2
  by_cases h : ∃ u, G.Adj w u ∧ G.Adj u v
  · obtain ⟨u, h1, h2⟩ := h
    exact ⟨v, w, u, hvw, h1, h2⟩
  · exfalso
    have hlt : od G w < od G v := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨w, hw, fun hww => hl w (mem_filter.mp hww).2⟩
      · intro x hx
        have hwx : G.Adj w x := (mem_filter.mp hx).2
        have hxv : x ≠ v := by
          rintro rfl
          exact hnd _ _ hvw hwx
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases hsemi x v hxv with h' | h'
        · exact absurd ⟨x, hwx, h'⟩ h
        · exact h'
    exact absurd (hv w (mem_univ _)) (not_le.mpr hlt)

end CHAux

open CHAux in
theorem solution (r : ℕ) (hr : 0 < r) {V : Type} [Fintype V]
    [Nonempty V] (G : Digraph V) (hloop : ∀ v, ¬ G.Adj v v)
    (hsemi : ∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u)
    (hdeg : ∀ v, r ≤ G.outDegree v) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ * r < Fintype.card V + r ∧ G.HasCycleOfLength ℓ := by
  classical
  have hdeg' : ∀ v, r ≤ od G v := fun v => outDegree_eq G v ▸ hdeg v
  by_cases hd : ∃ u v, G.Adj u v ∧ G.Adj v u
  · obtain ⟨u, v, h1, h2⟩ := hd
    refine ⟨2, le_rfl, ?_, cycle_two G hloop h1 h2⟩
    have hlt : od G u < Fintype.card V := by
      have := Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨u, Finset.mem_univ u, hloop u⟩ :
          Finset.univ.filter (fun w => G.Adj u w) ⊂ Finset.univ)
      rwa [Finset.card_univ] at this
    have := hdeg' u
    omega
  · have hnd : ∀ u v, G.Adj u v → ¬ G.Adj v u := fun u v h1 h2 => hd ⟨u, v, h1, h2⟩
    have h2 := two_mul_lt G r hnd hdeg'
    obtain ⟨a, b, c, hab, hbc, hca⟩ :=
      exists_triangle G hnd hsemi (fun v => lt_of_lt_of_le hr (hdeg' v))
    exact ⟨3, by norm_num, by omega, cycle_three G hloop hab hbc hca⟩


