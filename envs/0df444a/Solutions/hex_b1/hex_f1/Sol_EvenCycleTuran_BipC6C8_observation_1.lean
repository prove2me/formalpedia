-- Prove2me | solution 1 for EvenCycleTuran.BipC6C8.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:21:42.529949+00:00
-- url     : https://prove2.me/submissions/522b82e4-0eaa-477f-b8b2-10392d72c261

import Mathlib
import Definitions.hex_d0.hex_a8.Def_EvenCycleTuran_BipC6C8_Setting
open Finset SimpleGraph

/-- Eight distinct vertices with consecutive (cyclic) adjacencies give a copy of `C₈`. -/
theorem bipc6c8_not_c8free {V : Type*} {G : SimpleGraph V} (u : Fin 8 → V)
    (hu : Function.Injective u) (hadj : ∀ i : Fin 8, G.Adj (u i) (u (i + 1))) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  intro h
  apply h 8 rfl
  refine ⟨⟨⟨u, fun {i j} hij => ?_⟩, hu⟩⟩
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have : i = j + 1 := by rw [← hij]; abel
    subst this; exact (hadj j).symm
  · have : j = i + 1 := by rw [← hij]; abel
    subst this; exact hadj i

theorem bipc6c8_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B) {x y : V}
    (h : G.Adj x y) : x ∈ A ↔ y ∉ A := by
  rcases hAB.2.2 x y h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun _ hyA => Finset.disjoint_left.mp hAB.1 hyA hy, fun _ => hx⟩
  · exact ⟨fun hxA => (Finset.disjoint_left.mp hAB.1 hxA hx).elim, fun hn => (hn hy).elim⟩

/-- An 8-cycle `x₀ x₁ … x₇ x₀` on eight distinct vertices contradicts `C₈`-freeness. -/
theorem bipc6c8_cycle8 {V : Type*} {G : SimpleGraph V} (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (hn : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup) (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2)
    (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5)
    (h56 : G.Adj x5 x6) (h67 : G.Adj x6 x7) (h70 : G.Adj x7 x0) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  refine bipc6c8_not_c8free ![x0, x1, x2, x3, x4, x5, x6, x7] ?_ ?_
  · rw [← List.nodup_ofFn]; exact hn
  · intro i; fin_cases i <;> assumption

/-- Pick a vertex of a fat pair's common neighbourhood outside a 3-set. -/
theorem bipc6c8_fresh {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : Finset V} (hp : EvenCycleTuran.BipC6C8.IsFatPair G p) (a b c : V) :
    ∃ z ∈ EvenCycleTuran.BipC6C8.commonNbrs G p, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  have h3 : ({a, b, c} : Finset V).card < (EvenCycleTuran.BipC6C8.commonNbrs G p).card :=
    lt_of_le_of_lt Finset.card_le_three (by have := hp.2; omega)
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
  exact ⟨z, hz, hz'⟩

theorem bipc6c8_mem_commonNbrs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b z : V}
    (h : z ∈ EvenCycleTuran.BipC6C8.commonNbrs G {a, b}) : G.Adj a z ∧ G.Adj b z := by
  classical
  unfold EvenCycleTuran.BipC6C8.commonNbrs at h
  simp at h
  exact h

theorem bipc6c8_ne_of_side {V : Type*} {A : Finset V} {p q : V} (hp : p ∈ A) (hq : q ∉ A) :
    p ≠ q := fun h => hq (h ▸ hp)

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G)
    (v w : Fin 6 → V) (hv : EvenCycleTuran.BipC6C8.IsFatHexagon G v)
    (hw : EvenCycleTuran.BipC6C8.IsFatHexagon G w)
    (h0 : w 0 = v 0) (h2 : w 2 = v 2) (h3 : w 3 = v 3) (hA : v 0 ∈ A)
    (hfat13 : EvenCycleTuran.BipC6C8.IsFatPair G {v 0, v 2})
    (hfat46 : EvenCycleTuran.BipC6C8.IsFatPair G {v 3, v 5})
    (hfat46' : EvenCycleTuran.BipC6C8.IsFatPair G {v 3, w 5}) (hne : v 5 ≠ w 5) :
    (EvenCycleTuran.BipC6C8.commonNbrs G {v 3, v 5} ∩
      EvenCycleTuran.BipC6C8.commonNbrs G {v 3, w 5}) \ {v 0, v 2} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hx
  obtain ⟨⟨hx35, hx3w⟩, hx0, hx2⟩ := hx
  obtain ⟨hx3, hx5⟩ := bipc6c8_mem_commonNbrs hx35
  obtain ⟨-, hxw⟩ := bipc6c8_mem_commonNbrs hx3w
  obtain ⟨y, hy, hyx, hy0, hy2⟩ := bipc6c8_fresh hfat46 x (v 0) (v 2)
  obtain ⟨hy3, hy5⟩ := bipc6c8_mem_commonNbrs hy
  obtain ⟨c, hc, hcw, hc3, hc5⟩ := bipc6c8_fresh hfat13 (w 5) (v 3) (v 5)
  obtain ⟨hc0, hc2⟩ := bipc6c8_mem_commonNbrs hc
  have hw50 : G.Adj (w 5) (v 0) := by have := hw.1.2 5; rwa [show (5 + 1 : Fin 6) = 0 from rfl, h0] at this
  have hw53 : w 5 ≠ v 3 := by rw [← h3]; exact fun e => absurd (hw.1.1 e) (by decide)
  have e01 := hv.1.2 0
  have e12 := hv.1.2 1
  have e23 := hv.1.2 2
  have e34 := hv.1.2 3
  have e45 := hv.1.2 4
  simp only [Fin.isValue, Fin.reduceAdd] at e01 e12 e23 e34 e45
  have d02 : v 0 ≠ v 2 := fun e => absurd (hv.1.1 e) (by decide)
  have d35 : v 3 ≠ v 5 := fun e => absurd (hv.1.1 e) (by decide)
  have m1 : v 1 ∉ A := (bipc6c8_side hAB e01).mp hA
  have m2 : v 2 ∈ A := by_contra fun h => m1 ((bipc6c8_side hAB e12).mpr h)
  have m3 : v 3 ∉ A := (bipc6c8_side hAB e23).mp m2
  have m4 : v 4 ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB e34).mpr h)
  have m5 : v 5 ∉ A := (bipc6c8_side hAB e45).mp m4
  have mc : c ∉ A := (bipc6c8_side hAB hc0).mp hA
  have mw : w 5 ∉ A := fun h => (bipc6c8_side hAB hw50).mp h hA
  have mx : x ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB hx3).mpr h)
  have my : y ∈ A := by_contra fun h => m3 ((bipc6c8_side hAB hy3).mpr h)
  apply bipc6c8_cycle8 x (w 5) (v 0) c (v 2) (v 3) y (v 5) _ hxw.symm hw50 hc0 hc2.symm e23 hy3
    hy5.symm hx5 hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
  and_intros
  all_goals first
    | assumption | exact Ne.symm ‹_› | exact List.nodup_nil | exact not_false
    | exact bipc6c8_ne_of_side (by assumption) (by assumption)
    | exact (bipc6c8_ne_of_side (by assumption) (by assumption)).symm
