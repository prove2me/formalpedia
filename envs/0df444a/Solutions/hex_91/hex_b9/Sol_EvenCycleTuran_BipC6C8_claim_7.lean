-- Prove2me | solution 1 for EvenCycleTuran.BipC6C8.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:31:30.966875+00:00
-- url     : https://prove2.me/submissions/1468edec-f2bd-4f1f-9f84-0b4a8e90dba1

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

/-- An 8-cycle `x₀ x₁ … x₇ x₀` on eight distinct vertices contradicts `C₈`-freeness. -/
theorem bipc6c8_cycle8 {V : Type*} {G : SimpleGraph V} (x0 x1 x2 x3 x4 x5 x6 x7 : V)
    (hn : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup) (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2)
    (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4) (h45 : G.Adj x4 x5)
    (h56 : G.Adj x5 x6) (h67 : G.Adj x6 x7) (h70 : G.Adj x7 x0) :
    ¬ EvenCycleTuran.C4Count.CycleFree {8} G := by
  refine bipc6c8_not_c8free ![x0, x1, x2, x3, x4, x5, x6, x7] ?_ ?_
  · rw [← List.nodup_ofFn]; exact hn
  · intro i; fin_cases i <;> assumption

/-- Hall's condition for at most four distinct 2-sets. -/
theorem bipc6c8_hall {V : Type*} [DecidableEq V] (t : Fin 4 → Finset V)
    (ht : Function.Injective t) (h2 : ∀ i, (t i).card = 2) (s : Finset (Fin 4)) :
    s.card ≤ (s.biUnion t).card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hsub : s.image t ⊆ (s.biUnion t).powersetCard 2 := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_biUnion_of_mem t hj, h2 j⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ ht, Finset.card_powersetCard] at hc
  have hu : 2 ≤ (s.biUnion t).card := by
    rw [← h2 i]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem t hi)
  have hs4 : s.card ≤ 4 := by simpa using Finset.card_le_univ s
  generalize (s.biUnion t).card = u at hc hu
  rcases Nat.lt_or_ge u 4 with h | h
  · interval_cases u <;> simp at hc <;> omega
  · omega

theorem bipc6c8_mem_commonNbrs' {V : Type*} [Fintype V] {G : SimpleGraph V} {p : Finset V}
    {a z : V} (h : z ∈ EvenCycleTuran.BipC6C8.commonNbrs G p) (ha : a ∈ p) : G.Adj a z := by
  classical
  unfold EvenCycleTuran.BipC6C8.commonNbrs at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h a ha

theorem bipc6c8_edge_mem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A h : Finset V} (hh : h ∈ EvenCycleTuran.BipC6C8.fatHypergraph G A) :
    ∃ p : Finset V, p ⊆ A ∧ p.card = 2 ∧ EvenCycleTuran.BipC6C8.commonNbrs G p = h := by
  classical
  unfold EvenCycleTuran.BipC6C8.fatHypergraph at hh
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
  exact ⟨p, hpA, hp2, by convert rfl⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hAB : EvenCycleTuran.BipC6C8.IsBipartition G A B)
    (hC8 : EvenCycleTuran.C4Count.CycleFree {8} G) :
    EvenCycleTuran.BipC6C8.BergeC4Free (EvenCycleTuran.BipC6C8.fatHypergraph G A) := by
  rintro ⟨x, y, z, w, h1, hh1, h2, hh2, h3, hh3, h4, hh4, hn, hhn, hx1, hy1, hy2, hz2, hz3, hw3,
    hw4, hx4⟩
  obtain ⟨p1, hA1, hc1, rfl⟩ := bipc6c8_edge_mem hh1
  obtain ⟨p2, hA2, hc2, rfl⟩ := bipc6c8_edge_mem hh2
  obtain ⟨p3, hA3, hc3, rfl⟩ := bipc6c8_edge_mem hh3
  obtain ⟨p4, hA4, hc4, rfl⟩ := bipc6c8_edge_mem hh4
  set t : Fin 4 → Finset V := ![p1, p2, p3, p4] with ht
  have tinj : Function.Injective t := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hhn
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> subst hij <;> tauto
  obtain ⟨f, finj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
    (bipc6c8_hall t tinj (fun i => by fin_cases i <;> assumption))
  have f0 : f 0 ∈ p1 := hf 0
  have f1 : f 1 ∈ p2 := hf 1
  have f2 : f 2 ∈ p3 := hf 2
  have f3 : f 3 ∈ p4 := hf 3
  have a0 := hA1 f0; have a1 := hA2 f1; have a2 := hA3 f2; have a3 := hA4 f3
  have ex1 := bipc6c8_mem_commonNbrs' hx1 f0
  have ey1 := bipc6c8_mem_commonNbrs' hy1 f0
  have ey2 := bipc6c8_mem_commonNbrs' hy2 f1
  have ez2 := bipc6c8_mem_commonNbrs' hz2 f1
  have ez3 := bipc6c8_mem_commonNbrs' hz3 f2
  have ew3 := bipc6c8_mem_commonNbrs' hw3 f2
  have ew4 := bipc6c8_mem_commonNbrs' hw4 f3
  have ex4 := bipc6c8_mem_commonNbrs' hx4 f3
  have side : ∀ a b, G.Adj a b → a ∈ A → b ∉ A := fun a b hab ha hb => by
    rcases hAB.2.2 a b hab with ⟨-, hb'⟩ | ⟨ha', -⟩
    · exact Finset.disjoint_left.mp hAB.1 hb hb'
    · exact Finset.disjoint_left.mp hAB.1 ha ha'
  have bx := side _ _ ex1 a0; have byy := side _ _ ey1 a0
  have bz := side _ _ ez2 a1; have bw := side _ _ ew3 a2
  have ne : ∀ a b, a ∈ A → b ∉ A → a ≠ b := fun a b ha hb e => hb (e ▸ ha)
  have d : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h e => h (finj e)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
    and_true, List.nodup_nil] at hn
  obtain ⟨⟨nxy, nxz, nxw⟩, ⟨nyz, nyw⟩, nzw⟩ := hn
  apply bipc6c8_cycle8 x (f 0) y (f 1) z (f 2) w (f 3) _ ex1.symm ey1 ey2.symm ez2 ez3.symm ew3
    ew4.symm ex4 hC8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
    and_true, List.nodup_nil]
  refine ⟨⟨(ne _ _ a0 bx).symm, nxy, (ne _ _ a1 bx).symm, nxz, (ne _ _ a2 bx).symm,
    nxw, (ne _ _ a3 bx).symm⟩, ⟨ne _ _ a0 byy, d 0 1 (by decide), ne _ _ a0 bz,
    d 0 2 (by decide), ne _ _ a0 bw, d 0 3 (by decide)⟩, ⟨(ne _ _ a1 byy).symm, nyz,
    (ne _ _ a2 byy).symm, nyw, (ne _ _ a3 byy).symm⟩, ⟨ne _ _ a1 bz, d 1 2 (by decide),
    ne _ _ a1 bw, d 1 3 (by decide)⟩, ⟨(ne _ _ a2 bz).symm, nzw, (ne _ _ a3 bz).symm⟩,
    ⟨ne _ _ a2 bw, d 2 3 (by decide)⟩, (ne _ _ a3 bw).symm⟩
