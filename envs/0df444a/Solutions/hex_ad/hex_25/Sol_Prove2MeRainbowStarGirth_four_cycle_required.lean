-- Prove2me | solution 1 for Prove2MeRainbowStarGirth.four_cycle_required
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:59:21.92419+00:00
-- url     : https://prove2.me/submissions/110cf003-22d8-4a11-9275-f2e7a7b4a9c7

import Definitions.hex_f2.hex_db.Def_Prove2MeRainbowStarGirth
import Mathlib

namespace RSGSol

open Prove2MeRainbowStarGirth

variable {V : Type} (G : SimpleGraph V) (label : Sym2 V → ℕ) (e : V → ℕ)

/-- Some earlier vertex of colour `true` forbids its colour at `v`. -/
def forb (g : V → Bool × ℕ) (v : V) : Prop :=
  ∃ x, e x < e v ∧ G.Adj x v ∧ label s(x, v) = (g x).2 ∧ (g x).1 = true

/-- Labels that `v` must avoid. -/
def Lset (g : V → Bool × ℕ) (v : V) (a : Bool) : Set ℕ :=
  {j | ∃ x, e x < e v ∧ G.Adj v x ∧ (g x).1 = a ∧ label s(v, x) = j} ∪
  {j | ∃ u x, e v < e u ∧ e x < e v ∧ G.Adj v u ∧ G.Adj x u ∧ label s(x, u) = (g x).2 ∧
      (g x).1 ≠ a ∧ label s(v, u) = j}

open Classical in
noncomputable def step (v : V) (g : V → Bool × ℕ) : Bool × ℕ :=
  (if forb G label e g v then false else true,
    sInf (Lset G label e g v (if forb G label e g v then false else true))ᶜ)

noncomputable def D : V → Bool × ℕ :=
  (InvImage.wf e wellFounded_lt).fix
    (fun v F => step G label e v (fun x => if h : e x < e v then F x h else (true, 0)))

theorem D_eq (v : V) :
    D G label e v = step G label e v (fun x => if e x < e v then D G label e x else (true, 0)) := by
  rw [D, WellFounded.fix_eq]
  simp only [dite_eq_ite]

theorem forb_congr {g : V → Bool × ℕ} {v : V} (hg : ∀ x, e x < e v → g x = D G label e x) :
    forb G label e g v ↔ forb G label e (D G label e) v := by
  constructor
  · rintro ⟨x, hx, h1, h2, h3⟩; exact ⟨x, hx, h1, by rw [← hg x hx]; exact h2, by rw [← hg x hx]; exact h3⟩
  · rintro ⟨x, hx, h1, h2, h3⟩; exact ⟨x, hx, h1, by rw [hg x hx]; exact h2, by rw [hg x hx]; exact h3⟩

theorem Lset_congr {g : V → Bool × ℕ} {v : V} (a : Bool) (hg : ∀ x, e x < e v → g x = D G label e x) :
    Lset G label e g v a = Lset G label e (D G label e) v a := by
  ext j
  simp only [Lset, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨x, hx, h1, h2, h3⟩ | ⟨u, x, hu, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨x, hx, h1, by rw [← hg x hx]; exact h2, h3⟩
    · exact Or.inr ⟨u, x, hu, hx, h1, h2, by rw [← hg x hx]; exact h3, by rw [← hg x hx]; exact h4, h5⟩
  · rintro (⟨x, hx, h1, h2, h3⟩ | ⟨u, x, hu, hx, h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨x, hx, h1, by rw [hg x hx]; exact h2, h3⟩
    · exact Or.inr ⟨u, x, hu, hx, h1, h2, by rw [hg x hx]; exact h3, by rw [hg x hx]; exact h4, h5⟩

open Classical in
theorem D_fst (v : V) :
    (D G label e v).1 = if forb G label e (D G label e) v then false else true := by
  rw [D_eq, step]
  simp only
  rw [forb_congr G label e (fun x hx => by simp [hx])]

open Classical in
theorem D_snd (v : V) :
    (D G label e v).2 = sInf (Lset G label e (D G label e) v (D G label e v).1)ᶜ := by
  have h1 := D_fst G label e v
  rw [D_eq, step]
  simp only
  rw [forb_congr G label e (fun x hx => by simp [hx]),
    Lset_congr G label e _ (fun x hx => by simp [hx])]

theorem common_sub (hG : NoCycle G 4) {v x : V} (hxv : x ≠ v) :
    Set.Subsingleton {u | G.Adj v u ∧ G.Adj x u} := by
  rintro u1 ⟨h1, h2⟩ u2 ⟨h3, h4⟩
  by_contra hne
  let p : G.Walk v v :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm
      (SimpleGraph.Walk.cons h4 (SimpleGraph.Walk.cons h3.symm SimpleGraph.Walk.nil)))
  apply hG v p _ rfl
  have a1 := G.ne_of_adj h1
  have a2 := G.ne_of_adj h2
  have a3 := G.ne_of_adj h3
  have a4 := G.ne_of_adj h4
  simp only [p, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    Sym2.eq_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals (try simp only [or_false, not_or])
  all_goals first
    | exact ⟨fun h => a2 h.symm, hne, fun h => a1 h.symm⟩
    | exact ⟨a4, hxv⟩
    | exact fun h => a3 h.symm
    | trivial
    | exact ⟨⟨fun h => a1 h.1, fun h => hxv h.1.symm⟩, ⟨fun h => hxv h.1.symm, fun h => a3 h.1⟩,
        fun h => a3 h.1, fun h => hne h.2⟩

theorem Lset_finite (hG : NoCycle G 4) (he : Function.Injective e) (g : V → Bool × ℕ) (v : V)
    (a : Bool) : (Lset G label e g v a).Finite := by
  have hE : {x | e x < e v}.Finite :=
    (Set.finite_Iio (e v)).preimage (he.injOn)
  have hU : (⋃ x ∈ {x | e x < e v}, {u | G.Adj v u ∧ G.Adj x u}).Finite :=
    hE.biUnion (fun x hx => (common_sub G hG (fun h => by
      subst h; exact lt_irrefl (e x) hx)).finite)
  refine ((hE.union hU).image (fun u => label s(v, u))).subset ?_
  rintro j (⟨x, hx, h1, -, rfl⟩ | ⟨u, x, -, hx, h1, h2, -, -, rfl⟩)
  · exact ⟨x, Or.inl hx, rfl⟩
  · exact ⟨u, Or.inr (Set.mem_biUnion hx ⟨h1, h2⟩), rfl⟩

theorem main (hG : NoCycle G 4) (he : Function.Injective e) :
    ¬ RainbowStar (C := Bool) G label := by
  classical
  intro h
  obtain ⟨v, hv⟩ := h (fun v => (D G label e v).1)
  have hmem : ∀ y, (D G label e y).2 ∉ Lset G label e (D G label e) y (D G label e y).1 := by
    intro y
    rw [D_snd]
    exact Nat.sInf_mem (Lset_finite G label e hG he _ y _).exists_notMem
  obtain ⟨w, hadj, hcol, hlab⟩ := hv (D G label e v).2
  rcases lt_trichotomy (e w) (e v) with hlt | heq | hgt
  · exact hmem v (by rw [← hlab]; exact Or.inl ⟨w, hlt, hadj, hcol, rfl⟩)
  · rw [he heq] at hadj; exact G.irrefl hadj
  · cases hA : (D G label e v).1 with
    | true =>
      have hf : forb G label e (D G label e) w := ⟨v, hgt, hadj, hlab, hA⟩
      have := D_fst G label e w
      rw [if_pos hf, hcol, hA] at this
      exact Bool.noConfusion this
    | false =>
      have hfw := D_fst G label e w
      rw [hcol, hA] at hfw
      have hf : forb G label e (D G label e) w := by
        by_contra hn; rw [if_neg hn] at hfw; exact Bool.noConfusion hfw
      obtain ⟨x, hx, hxw, hlx, hx1⟩ := hf
      rcases lt_trichotomy (e x) (e v) with hxv | hxv | hxv
      · exact hmem v (Or.inr ⟨w, x, hgt, hxv, hadj, hxw, hlx, by rw [hx1, hA]; decide, hlab⟩)
      · rw [he hxv, hA] at hx1; exact Bool.noConfusion hx1
      · exact hmem x (Or.inr ⟨w, v, hx, hxv, hxw, hadj, hlab, by rw [hA, hx1]; decide, hlx⟩)

end RSGSol

theorem solution {V : Type} [Countable V] (G : SimpleGraph V)
    (hG : Prove2MeRainbowStarGirth.NoCycle G 4) (label : Sym2 V → ℕ) :
    ¬ Prove2MeRainbowStarGirth.RainbowStar (C := Bool) G label := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  exact RSGSol.main G label e hG he
