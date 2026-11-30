-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.analyze_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:25:38.836736+00:00
-- url     : https://prove2.me/submissions/5fbd9e1f-7a17-451e-8d69-76ca558ad717

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
import Theorems.hex_58.hex_59.Thm_GirthFiltering_RandomFiltering_analyze_spec_rank
open scoped ENNReal
namespace GirthFiltering.RandomFiltering
namespace AnalyzeDFS

theorem ca_pure {α : Type} (a : α) : CostAdditive (pure a : Charged α) := by
  intro n; simp [runCharged, StateT.run, pure, StateT.pure]

theorem ca_tick : CostAdditive tick := by
  intro n; rfl

theorem ca_bind {α β : Type} {p : Charged α} {f : α → Charged β} (hp : CostAdditive p)
    (hf : ∀ a, CostAdditive (f a)) : CostAdditive (p >>= f) := by
  intro n
  have e1 : (p >>= f).run n = (f (p.run n).1).run (p.run n).2 := rfl
  have e0 : (p >>= f).run 0 = (f (p.run 0).1).run (p.run 0).2 := rfl
  simp only [runCharged]
  rw [e1, e0, hp n, hp 0, hf _ (n + _), hf _ (0 + _)]
  simp [runCharged, Nat.add_assoc]

theorem run_bind {α β : Type} {p : Charged α} {f : α → Charged β}
    (hf : ∀ a, CostAdditive (f a)) :
    runCharged (p >>= f) = ((runCharged (f (runCharged p).1)).1,
      (runCharged p).2 + (runCharged (f (runCharged p).1)).2) := by
  have e0 : (p >>= f).run 0 = (f (p.run 0).1).run (p.run 0).2 := rfl
  simp only [runCharged] at *
  rw [e0, hf _ (p.run 0).2]
  rfl

theorem run_pure {α : Type} (a : α) : runCharged (pure a : Charged α) = (a, 0) := rfl

theorem run_tick_bind {β : Type} (f : Unit → Charged β) (hf : ∀ a, CostAdditive (f a)) :
    runCharged (tick >>= f) = ((runCharged (f ())).1, 1 + (runCharged (f ())).2) :=
  run_bind hf

theorem pushAll_spec (vs stack : List ℕ) : CostAdditive (pushAll vs stack) ∧
    runCharged (pushAll vs stack) = (vs.reverse ++ stack, vs.length + 1) := by
  induction vs generalizing stack with
  | nil =>
    refine ⟨ca_bind ca_tick (fun _ => ca_pure _), ?_⟩
    rfl
  | cons v vs ih =>
    simp only [pushAll]
    refine ⟨ca_bind ca_tick (fun _ => (ih _).1), ?_⟩
    rw [run_tick_bind _ (fun _ => (ih _).1), (ih _).2]
    simp; omega

theorem cLength_spec {α : Type} (xs : List α) : CostAdditive (cLength xs) ∧
    runCharged (cLength xs) = (xs.length, xs.length + 1) := by
  induction xs with
  | nil => exact ⟨ca_bind ca_tick (fun _ => ca_pure _), rfl⟩
  | cons x xs ih =>
    simp only [cLength]
    have hc : ∀ a : Unit, CostAdditive (cLength xs >>= fun n => pure (n + 1)) :=
      fun _ => ca_bind ih.1 (fun _ => ca_pure _)
    refine ⟨ca_bind ca_tick hc, ?_⟩
    rw [run_tick_bind _ hc, run_bind (fun _ => ca_pure _), ih.2]
    simp [run_pure]; omega

theorem mem_update_adj (adj : ℕ → List ℕ) (e : ActiveEdge) (x y : ℕ) :
    y ∈ (Function.update (Function.update adj e.u (e.v :: adj e.u)) e.v
      (e.u :: Function.update adj e.u (e.v :: adj e.u) e.v)) x ↔
      y ∈ adj x ∨ e.Joins x y := by
  unfold ActiveEdge.Joins
  by_cases h1 : x = e.v <;> by_cases h2 : x = e.u
  · subst h1; simp [Function.update, h2]; tauto
  · subst h1; simp [Function.update, h2]; tauto
  · subst h2; simp [Function.update, h1]; tauto
  · simp [Function.update, h1, h2]; tauto

theorem len_update_adj (adj : ℕ → List ℕ) (e : ActiveEdge) (x : ℕ) :
    ((Function.update (Function.update adj e.u (e.v :: adj e.u)) e.v
      (e.u :: Function.update adj e.u (e.v :: adj e.u) e.v)) x).length =
      (adj x).length + (if e.u = x then 1 else 0) + (if e.v = x then 1 else 0) := by
  by_cases h1 : x = e.v <;> by_cases h2 : x = e.u
  · subst h1; simp [Function.update, h2]
  · subst h1; simp [Function.update, h2, Ne.symm h2]
  · subst h2; simp [Function.update, h1, Ne.symm h1]
  · simp [Function.update, h1, h2, Ne.symm h1, Ne.symm h2]

theorem mem_listVertices {L : List ActiveEdge} {x : ℕ} :
    x ∈ listVertices L ↔ ∃ e ∈ L, e.u = x ∨ e.v = x := by
  simp only [listVertices, List.mem_toFinset, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr h⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

theorem listAdj_cons {e : ActiveEdge} {L : List ActiveEdge} {a b : ℕ} :
    listAdj (e :: L) a b ↔ e.Joins a b ∨ listAdj L a b := by
  simp [listAdj]

theorem buildAdj_spec (es : List ActiveEdge) : ∀ (adj : ℕ → List ℕ) (roots : List ℕ),
    CostAdditive (buildAdj es adj roots) ∧
    (runCharged (buildAdj es adj roots)).2 = es.length + 1 ∧
    (∀ x y, y ∈ (runCharged (buildAdj es adj roots)).1.1 x ↔ y ∈ adj x ∨ listAdj es x y) ∧
    (∀ x, x ∈ (runCharged (buildAdj es adj roots)).1.2 ↔ x ∈ roots ∨ x ∈ listVertices es) ∧
    (runCharged (buildAdj es adj roots)).1.2.length = roots.length + 2 * es.length ∧
    (∀ S : Finset ℕ, listVertices es ⊆ S →
      ∑ x ∈ S, ((runCharged (buildAdj es adj roots)).1.1 x).length =
        ∑ x ∈ S, (adj x).length + 2 * es.length) ∧
    (∀ x, x ∉ listVertices es → (runCharged (buildAdj es adj roots)).1.1 x = adj x) := by
  induction es with
  | nil =>
    intro adj roots
    refine ⟨ca_bind ca_tick (fun _ => ca_pure _), rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y; simp [runCharged, StateT.run, listAdj]; rfl
    · intro x; simp [listVertices]; rfl
    · rfl
    · intro S _; rfl
    · intro x _; rfl
  | cons e es ih =>
    intro adj roots
    simp only [buildAdj]
    set adj2 := Function.update (Function.update adj e.u (e.v :: adj e.u)) e.v
      (e.u :: Function.update adj e.u (e.v :: adj e.u) e.v) with hadj2
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih adj2 (e.u :: e.v :: roots)
    refine ⟨ca_bind ca_tick (fun _ => h1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [run_tick_bind _ (fun _ => h1), h2]; simp; omega
    · intro x y
      rw [run_tick_bind _ (fun _ => h1)]
      simp only
      rw [h3, mem_update_adj, listAdj_cons]
      tauto
    · intro x
      rw [run_tick_bind _ (fun _ => h1)]
      simp only
      rw [h4]
      simp only [List.mem_cons, mem_listVertices]
      constructor
      · rintro ((rfl | rfl | h) | ⟨f, hf, hh⟩)
        · exact Or.inr ⟨e, Or.inl rfl, Or.inl rfl⟩
        · exact Or.inr ⟨e, Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨f, Or.inr hf, hh⟩
      · rintro (h | ⟨f, hf, hh⟩)
        · exact Or.inl (Or.inr (Or.inr h))
        · rcases hf with rfl | hf
          · rcases hh with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr ⟨f, hf, hh⟩
    · rw [run_tick_bind _ (fun _ => h1)]
      simp only
      rw [h5]; simp; ring
    · intro S hS
      rw [run_tick_bind _ (fun _ => h1)]
      simp only
      have hS' : listVertices es ⊆ S := by
        intro x hx
        obtain ⟨f, hf, hh⟩ := mem_listVertices.1 hx
        exact hS (mem_listVertices.2 ⟨f, List.mem_cons_of_mem _ hf, hh⟩)
      have hu : e.u ∈ S := hS (mem_listVertices.2 ⟨e, List.mem_cons_self, Or.inl rfl⟩)
      have hv : e.v ∈ S := hS (mem_listVertices.2 ⟨e, List.mem_cons_self, Or.inr rfl⟩)
      rw [h6 S hS']
      simp only [hadj2, len_update_adj, Finset.sum_add_distrib, Finset.sum_ite_eq, hu, hv,
        if_true, List.length_cons]
      ring
    · intro x hx
      rw [run_tick_bind _ (fun _ => h1)]
      simp only
      have hx' : x ∉ listVertices es := by
        intro h; apply hx
        obtain ⟨f, hf, hh⟩ := mem_listVertices.1 h
        exact mem_listVertices.2 ⟨f, List.mem_cons_of_mem _ hf, hh⟩
      have hxu : x ≠ e.u := by
        intro h; apply hx; exact mem_listVertices.2 ⟨e, List.mem_cons_self, Or.inl h.symm⟩
      have hxv : x ≠ e.v := by
        intro h; apply hx; exact mem_listVertices.2 ⟨e, List.mem_cons_self, Or.inr h.symm⟩
      rw [h7 x hx']
      simp [hadj2, Function.update, hxu, hxv]


/-! ## Flood -/

section Flood
variable (adj : ℕ → List ℕ) (D : Finset ℕ)

def stepU (mark : ℕ → ℕ) (a b : ℕ) : Prop := mark a = 0 ∧ b ∈ adj a

def PP (mark : ℕ → ℕ) (stack : List ℕ) (x : ℕ) : Prop :=
  mark x = 0 ∧ ∃ s ∈ stack, Relation.ReflTransGen (stepU adj mark) s x

noncomputable def reachSet (mark : ℕ → ℕ) (stack : List ℕ) : Finset ℕ := by
  classical exact D.filter (PP adj mark stack)

theorem mem_reachSet {mark : ℕ → ℕ} {stack : List ℕ} {x : ℕ} :
    x ∈ reachSet adj D mark stack ↔ x ∈ D ∧ PP adj mark stack x := by
  unfold reachSet; simp

def psi (mark : ℕ → ℕ) (stack : List ℕ) : ℕ :=
  stack.length + ∑ x ∈ D.filter (fun x => mark x = 0), (adj x).length

def W (mark : ℕ → ℕ) : ℕ :=
  ∑ x ∈ D.filter (fun x => mark x = 0), (2 * (adj x).length + 3)

theorem flood_ca : ∀ (fuel root : ℕ) (stack : List ℕ) (mark : ℕ → ℕ),
    CostAdditive (flood fuel adj root stack mark) := by
  intro fuel
  induction fuel with
  | zero => intro root stack mark; exact ca_bind ca_tick (fun _ => ca_pure _)
  | succ fuel ih =>
    intro root stack mark
    simp only [flood]
    refine ca_bind ca_tick (fun _ => ?_)
    rcases stack with _ | ⟨v, rest⟩
    · exact ca_pure _
    · simp only
      split_ifs
      · exact ih _ _ _
      · exact ca_bind (pushAll_spec _ _).1
          (fun _ => ca_bind (ih _ _ _) (fun p => by obtain ⟨m, c⟩ := p; exact ca_pure _))

theorem rtg_marked {mark : ℕ → ℕ} {s x : ℕ} (hs : mark s ≠ 0)
    (h : Relation.ReflTransGen (stepU adj mark) s x) : x = s := by
  rcases Relation.ReflTransGen.cases_head h with h1 | ⟨c, hc, _⟩
  · exact h1.symm
  · exact absurd hc.1 hs

theorem rtg_mono {m1 m2 : ℕ → ℕ} (hm : ∀ a, m1 a = 0 → m2 a = 0) {s x : ℕ}
    (h : Relation.ReflTransGen (stepU adj m1) s x) :
    Relation.ReflTransGen (stepU adj m2) s x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hm _ hbc.1, hbc.2⟩

theorem PP_marked_head {mark : ℕ → ℕ} {v : ℕ} {rest : List ℕ} (hv : mark v ≠ 0) (x : ℕ) :
    PP adj mark (v :: rest) x ↔ PP adj mark rest x := by
  unfold PP
  constructor
  · rintro ⟨hx, s, hs, hr⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact absurd ((rtg_marked adj hv hr) ▸ hx) hv
    · exact ⟨hx, s, hs, hr⟩
  · rintro ⟨hx, s, hs, hr⟩
    exact ⟨hx, s, List.mem_cons_of_mem _ hs, hr⟩

theorem surgery {mark : ℕ → ℕ} {v root : ℕ} {s x : ℕ}
    (h : Relation.ReflTransGen (stepU adj mark) s x) :
    x = v ∨ Relation.ReflTransGen (stepU adj (Function.update mark v (root + 1))) s x ∨
      ∃ y ∈ adj v, Relation.ReflTransGen (stepU adj (Function.update mark v (root + 1))) y x := by
  induction h with
  | refl => exact Or.inr (Or.inl Relation.ReflTransGen.refl)
  | @tail b c _ hbc ih =>
    by_cases hb : b = v
    · subst hb; exact Or.inr (Or.inr ⟨c, hbc.2, Relation.ReflTransGen.refl⟩)
    · have hstep : stepU adj (Function.update mark v (root + 1)) b c :=
        ⟨by rw [Function.update_of_ne hb]; exact hbc.1, hbc.2⟩
      rcases ih with h1 | h1 | ⟨y, hy, h1⟩
      · exact absurd h1 hb
      · exact Or.inr (Or.inl (h1.tail hstep))
      · exact Or.inr (Or.inr ⟨y, hy, h1.tail hstep⟩)

theorem PP_key {mark : ℕ → ℕ} {v root : ℕ} {rest : List ℕ} (hv : mark v = 0) (x : ℕ) :
    PP adj mark (v :: rest) x ↔
      x = v ∨ PP adj (Function.update mark v (root + 1)) ((adj v).reverse ++ rest) x := by
  have hm1v : Function.update mark v (root + 1) v ≠ 0 := by simp
  have hmono : ∀ a, Function.update mark v (root + 1) a = 0 → mark a = 0 := by
    intro a ha
    by_cases hav : a = v
    · subst hav; exact absurd ha hm1v
    · rwa [Function.update_of_ne hav] at ha
  by_cases hxv : x = v
  · subst hxv
    simp only [true_or, iff_true]
    exact ⟨hv, x, List.mem_cons_self, Relation.ReflTransGen.refl⟩
  · simp only [hxv, false_or]
    unfold PP
    rw [Function.update_of_ne hxv]
    constructor
    · rintro ⟨hx, s, hs, hr⟩
      refine ⟨hx, ?_⟩
      rcases surgery adj (root := root) hr with h1 | h1 | ⟨y, hy, h1⟩
      · exact absurd h1 hxv
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact absurd (rtg_marked adj hm1v h1) hxv
        · exact ⟨s, List.mem_append_right _ hs, h1⟩
      · exact ⟨y, List.mem_append_left _ (List.mem_reverse.2 hy), h1⟩
    · rintro ⟨hx, s, hs, hr⟩
      refine ⟨hx, ?_⟩
      have hr' := rtg_mono adj hmono hr
      rcases List.mem_append.1 hs with hs | hs
      · exact ⟨v, List.mem_cons_self,
          Relation.ReflTransGen.head ⟨hv, List.mem_reverse.1 hs⟩ hr'⟩
      · exact ⟨s, List.mem_cons_of_mem _ hs, hr'⟩


theorem filter_update_erase (mark : ℕ → ℕ) (v root : ℕ) :
    D.filter (fun x => Function.update mark v (root + 1) x = 0) =
      (D.filter (fun x => mark x = 0)).erase v := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  by_cases hxv : x = v
  · subst hxv; simp
  · simp [hxv]

open Classical in
theorem flood_spec (root : ℕ) (hD : ∀ x y, y ∈ adj x → y ∈ D) :
    ∀ (fuel : ℕ) (stack : List ℕ) (mark : ℕ → ℕ), (∀ s ∈ stack, s ∈ D) →
      psi adj D mark stack ≤ fuel →
      (runCharged (flood fuel adj root stack mark)).1.1 =
        (fun x => if PP adj mark stack x then root + 1 else mark x) ∧
      (runCharged (flood fuel adj root stack mark)).1.2 = (reachSet adj D mark stack).card ∧
      (runCharged (flood fuel adj root stack mark)).2 +
        W adj D (runCharged (flood fuel adj root stack mark)).1.1 ≤
          1 + stack.length + W adj D mark := by
  have hnil : ∀ mark : ℕ → ℕ, (fun x => if PP adj mark [] x then root + 1 else mark x) = mark ∧
      reachSet adj D mark [] = ∅ := by
    intro mark
    refine ⟨funext fun x => by simp [PP], ?_⟩
    ext x; simp [mem_reachSet, PP]
  intro fuel
  induction fuel with
  | zero =>
    intro stack mark _ hpsi
    have : stack = [] := by
      unfold psi at hpsi; exact List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨h1, h2⟩ := hnil mark
    refine ⟨h1.symm ▸ rfl, by rw [h2]; rfl, ?_⟩
    show 1 + W adj D mark ≤ 1 + 0 + W adj D mark
    omega
  | succ fuel ih =>
    intro stack mark hS hpsi
    rcases stack with _ | ⟨v, rest⟩
    · obtain ⟨h1, h2⟩ := hnil mark
      refine ⟨h1.symm ▸ rfl, by rw [h2]; rfl, ?_⟩
      show 1 + W adj D mark ≤ 1 + 0 + W adj D mark
      omega
    · have hpsi' : psi adj D mark (v :: rest) =
          psi adj D mark rest + 1 := by
        unfold psi; simp; omega
      have hvD : v ∈ D := hS v List.mem_cons_self
      have hrD : ∀ s ∈ rest, s ∈ D := fun s hs => hS s (List.mem_cons_of_mem _ hs)
      simp only [flood]
      by_cases hv : mark v = 0
      · rw [if_neg (by simpa using hv)]
        set mark1 := Function.update mark v (root + 1) with hm1
        have hca2 : ∀ st : List ℕ, CostAdditive (do
            let __x ← flood fuel adj root st mark1
            pure (__x.1, __x.2 + 1) : Charged ((ℕ → ℕ) × ℕ)) :=
          fun st => ca_bind (flood_ca adj _ _ _ _) (fun _ => ca_pure _)
        rw [run_tick_bind _ (fun _ => ca_bind (pushAll_spec _ _).1 hca2),
          run_bind hca2, (pushAll_spec (adj v) rest).2]
        simp only
        rw [run_bind (fun _ => ca_pure _), run_pure]
        simp only
        have hst : ∀ s ∈ (adj v).reverse ++ rest, s ∈ D := by
          intro s hs
          rcases List.mem_append.1 hs with hs | hs
          · exact hD v s (List.mem_reverse.1 hs)
          · exact hrD s hs
        have hsum : ∑ x ∈ D.filter (fun x => mark x = 0), (adj x).length =
            (adj v).length + ∑ x ∈ D.filter (fun x => mark1 x = 0), (adj x).length := by
          rw [hm1, filter_update_erase]
          exact (Finset.add_sum_erase _ (fun x => (adj x).length) (by simp [hvD, hv])).symm
        have hW : W adj D mark = (2 * (adj v).length + 3) + W adj D mark1 := by
          unfold W
          rw [hm1, filter_update_erase]
          exact (Finset.add_sum_erase _ (fun x => 2 * (adj x).length + 3)
            (by simp [hvD, hv])).symm
        have hpsi1 : psi adj D mark1 ((adj v).reverse ++ rest) ≤ fuel := by
          unfold psi at hpsi hpsi' ⊢
          simp only [List.length_append, List.length_reverse] at hpsi' ⊢
          omega
        obtain ⟨i1, i2, i3⟩ := ih _ mark1 hst hpsi1
        have hkey := fun x => PP_key adj (root := root) (rest := rest) hv x
        have hm1v : mark1 v ≠ 0 := by simp [hm1]
        have hPv : ¬ PP adj mark1 ((adj v).reverse ++ rest) v := fun h => hm1v h.1
        refine ⟨?_, ?_, ?_⟩
        · rw [i1]
          funext x
          by_cases hxv : x = v
          · subst hxv
            rw [if_neg hPv, if_pos ((hkey x).2 (Or.inl rfl))]
            simp [hm1]
          · have := hkey x
            simp only [hxv, false_or] at this
            by_cases hP : PP adj mark (v :: rest) x
            · rw [if_pos hP, if_pos (this.1 hP)]
            · rw [if_neg hP, if_neg (fun h => hP (this.2 h)), hm1, Function.update_of_ne hxv]
        · rw [i2]
          have : reachSet adj D mark (v :: rest) =
              insert v (reachSet adj D mark1 ((adj v).reverse ++ rest)) := by
            ext x
            simp only [Finset.mem_insert, mem_reachSet]
            rw [hkey x]
            constructor
            · rintro ⟨hx, h | h⟩
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
            · rintro (rfl | ⟨hx, h⟩)
              · exact ⟨hvD, Or.inl rfl⟩
              · exact ⟨hx, Or.inr h⟩
          rw [this, Finset.card_insert_of_notMem (fun h => hPv ((mem_reachSet adj D).1 h).2)]
        · simp only [List.length_append, List.length_reverse, List.length_cons] at i3 ⊢
          omega
      · rw [if_pos (by simpa using hv)]
        rw [run_tick_bind _ (fun _ => flood_ca adj _ _ _ _)]
        obtain ⟨i1, i2, i3⟩ := ih rest mark hrD (by omega)
        have hkey := PP_marked_head adj (rest := rest) hv
        refine ⟨?_, ?_, ?_⟩
        · simp only
          rw [i1]
          funext x
          simp only [hkey]
        · simp only
          rw [i2]
          congr 1
          ext x
          simp only [mem_reachSet, hkey]
        · simp only [List.length_cons] at i3 ⊢
          omega


end Flood


/-! ## scanRoots -/

section Scan
variable (adj : ℕ → List ℕ) (D : Finset ℕ)

def conn : ℕ → ℕ → Prop := Relation.ReflTransGen (fun a b => b ∈ adj a)

structure Inv (mark : ℕ → ℕ) : Prop where
  i1 : ∀ x, mark x ≠ 0 → x ∈ D
  i2 : ∀ x y, conn adj x y → mark x = mark y
  i3 : ∀ x, mark x ≠ 0 → conn adj (mark x - 1) x

theorem scan_ca (budget : ℕ) : ∀ (roots : List ℕ) (mark : ℕ → ℕ),
    CostAdditive (scanRoots budget adj roots mark) := by
  intro roots
  induction roots with
  | nil => intro mark; exact ca_bind ca_tick (fun _ => ca_pure _)
  | cons v vs ih =>
    intro mark
    simp only [scanRoots]
    refine ca_bind ca_tick (fun _ => ?_)
    split_ifs
    · exact ih _
    · exact ca_bind (flood_ca adj _ _ _ _) (fun _ => ca_bind (ih _) (fun _ => ca_pure _))

theorem flood_root {mark : ℕ → ℕ} (hI : Inv adj D mark) {v : ℕ} (hv : mark v = 0) (x : ℕ) :
    PP adj mark [v] x ↔ conn adj v x := by
  constructor
  · rintro ⟨-, s, hs, hr⟩
    rw [List.mem_singleton] at hs
    subst hs
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih hbc.2
  · intro h
    refine ⟨(hI.i2 _ _ h) ▸ hv, v, List.mem_singleton_self _, ?_⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hvb hbc ih =>
      exact ih.tail ⟨(hI.i2 _ _ hvb) ▸ hv, hbc⟩

theorem conn_symm (hsym : ∀ x y, y ∈ adj x → x ∈ adj y) {a b : ℕ} (h : conn adj a b) :
    conn adj b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

theorem conn_mem (hD : ∀ x y, y ∈ adj x → y ∈ D) {a b : ℕ} (h : conn adj a b) (ha : a ∈ D) :
    b ∈ D := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hD _ _ hbc

open Classical in
theorem scan_spec (budget : ℕ) (hD : ∀ x y, y ∈ adj x → y ∈ D)
    (hsym : ∀ x y, y ∈ adj x → x ∈ adj y)
    (hbud : 1 + ∑ x ∈ D, (adj x).length ≤ budget) :
    ∀ (roots : List ℕ) (mark : ℕ → ℕ), (∀ r ∈ roots, r ∈ D) → Inv adj D mark →
      Inv adj D (runCharged (scanRoots budget adj roots mark)).1.1 ∧
      (∀ x, mark x ≠ 0 → (runCharged (scanRoots budget adj roots mark)).1.1 x = mark x) ∧
      (∀ x ∈ roots, (runCharged (scanRoots budget adj roots mark)).1.1 x ≠ 0) ∧
      (runCharged (scanRoots budget adj roots mark)).1.2.1 +
          (D.filter (fun x => mark x ≠ 0)).card =
        (D.filter (fun x => (runCharged (scanRoots budget adj roots mark)).1.1 x ≠ 0)).card ∧
      (runCharged (scanRoots budget adj roots mark)).1.2.2 +
          ((D.filter (fun x => mark x ≠ 0)).image mark).card =
        ((D.filter (fun x => (runCharged (scanRoots budget adj roots mark)).1.1 x ≠ 0)).image
          (runCharged (scanRoots budget adj roots mark)).1.1).card ∧
      (runCharged (scanRoots budget adj roots mark)).2 +
          W adj D (runCharged (scanRoots budget adj roots mark)).1.1 ≤
        3 * roots.length + 1 + W adj D mark := by
  intro roots
  induction roots with
  | nil =>
    intro mark _ hI
    have e : runCharged (scanRoots budget adj [] mark) = ((mark, 0, 0), 1) := rfl
    rw [e]
    refine ⟨hI, fun _ _ => rfl, by simp, by simp, by simp, ?_⟩
    simp
  | cons v vs ih =>
    intro mark hR hI
    have hvD : v ∈ D := hR v List.mem_cons_self
    have hvs : ∀ r ∈ vs, r ∈ D := fun r hr => hR r (List.mem_cons_of_mem _ hr)
    simp only [scanRoots]
    by_cases hv : mark v = 0
    · rw [if_neg (by simpa using hv)]
      have hca3 : ∀ p : (ℕ → ℕ) × ℕ, CostAdditive (do
          let __x_1 ← scanRoots budget adj vs p.1
          pure (__x_1.1, p.2 + __x_1.2.1, __x_1.2.2 + 1) : Charged ((ℕ → ℕ) × ℕ × ℕ)) :=
        fun p => ca_bind (scan_ca adj _ _ _) (fun _ => ca_pure _)
      rw [run_tick_bind _ (fun _ => ca_bind (flood_ca adj _ _ _ _) hca3), run_bind hca3,
        run_bind (fun _ => ca_pure _), run_pure]
      simp only
      have hpsi : psi adj D mark [v] ≤ budget := by
        unfold psi
        have := Finset.sum_le_sum_of_subset (f := fun x => (adj x).length)
          (Finset.filter_subset (fun x => mark x = 0) D)
        simp only [List.length_singleton] at this ⊢
        omega
      obtain ⟨f1, f2, f3⟩ := flood_spec adj D v hD budget [v] mark (by simpa using hvD) hpsi
      set F := runCharged (flood budget adj v [v] mark) with hF
      have hm1 : ∀ x, F.1.1 x = if conn adj v x then v + 1 else mark x := by
        intro x
        rw [f1]
        simp only [flood_root adj D hI hv x]
      have hm1v : F.1.1 v ≠ 0 := by rw [hm1, if_pos (show conn adj v v from Relation.ReflTransGen.refl)]; omega
      have hkeep : ∀ x, mark x ≠ 0 → F.1.1 x = mark x := by
        intro x hx
        rw [hm1, if_neg]
        intro hc; exact hx ((hI.i2 _ _ hc) ▸ hv)
      have hI1 : Inv adj D F.1.1 := by
        constructor
        · intro x hx
          rw [hm1] at hx
          split_ifs at hx with hc
          · exact conn_mem adj D hD hc hvD
          · exact hI.i1 x hx
        · intro x y hxy
          rw [hm1, hm1]
          by_cases hc : conn adj v x
          · rw [if_pos hc, if_pos (show conn adj v y from Relation.ReflTransGen.trans hc hxy)]
          · have hc' : ¬ conn adj v y := fun h => hc (Relation.ReflTransGen.trans h (conn_symm adj hsym hxy))
            rw [if_neg hc, if_neg hc']
            exact hI.i2 x y hxy
        · intro x hx
          rw [hm1] at hx ⊢
          split_ifs at hx ⊢ with hc
          · simpa using hc
          · exact hI.i3 x hx
      obtain ⟨j1, j2, j3, j4, j5, j6⟩ := ih F.1.1 hvs hI1
      set S := runCharged (scanRoots budget adj vs F.1.1) with hS
      have hreach : reachSet adj D mark [v] = D.filter (fun x => conn adj v x) := by
        ext x; rw [mem_reachSet, Finset.mem_filter, flood_root adj D hI hv x]
      have hfilt : D.filter (fun x => F.1.1 x ≠ 0) =
          D.filter (fun x => mark x ≠ 0) ∪ D.filter (fun x => conn adj v x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, hm1]
        by_cases hc : conn adj v x
        · simp [hc]; try tauto
        · simp [hc]
      have hdisj : Disjoint (D.filter (fun x => mark x ≠ 0)) (D.filter (fun x => conn adj v x)) := by
        rw [Finset.disjoint_filter]
        intro x _ hx hc
        exact hx ((hI.i2 _ _ hc) ▸ hv)
      have himg : (D.filter (fun x => F.1.1 x ≠ 0)).image F.1.1 =
          insert (v + 1) ((D.filter (fun x => mark x ≠ 0)).image mark) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨x, ⟨hxD, hx⟩, rfl⟩
          by_cases hc : conn adj v x
          · left; rw [hm1, if_pos hc]
          · right
            rw [hm1, if_neg hc] at hx ⊢
            exact ⟨x, ⟨hxD, hx⟩, rfl⟩
        · rintro (rfl | ⟨x, ⟨hxD, hx⟩, rfl⟩)
          · exact ⟨v, ⟨hvD, hm1v⟩, by rw [hm1, if_pos (show conn adj v v from Relation.ReflTransGen.refl)]⟩
          · exact ⟨x, ⟨hxD, by rw [hkeep x hx]; exact hx⟩, hkeep x hx⟩
      have hnot : v + 1 ∉ (D.filter (fun x => mark x ≠ 0)).image mark := by
        simp only [Finset.mem_image, Finset.mem_filter]
        rintro ⟨x, ⟨_, hx⟩, hxv⟩
        have h3 := hI.i3 x hx
        rw [hxv] at h3
        simp only [Nat.add_sub_cancel] at h3
        exact hx ((hI.i2 _ _ h3) ▸ hv)
      refine ⟨j1, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [j2 x (by rw [hkeep x hx]; exact hx), hkeep x hx]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [j2 _ hm1v]; exact hm1v
        · exact j3 x hx
      · rw [← j4, hfilt, Finset.card_union_of_disjoint hdisj, f2, hreach]
        ring
      · rw [← j5, himg, Finset.card_insert_of_notMem hnot]
        ring
      · simp only [List.length_cons, List.length_nil] at f3 ⊢
        omega
    · rw [if_pos (by simpa using hv)]
      rw [run_tick_bind _ (fun _ => scan_ca adj _ _ _)]
      simp only
      obtain ⟨j1, j2, j3, j4, j5, j6⟩ := ih mark hvs hI
      refine ⟨j1, j2, ?_, j4, j5, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [j2 _ hv]; exact hv
        · exact j3 x hx
      · simp only [List.length_cons]; omega

end Scan


/-! ## analyze -/

theorem listAdj_mem {L : List ActiveEdge} {a b : ℕ} (h : listAdj L a b) :
    a ∈ listVertices L ∧ b ∈ listVertices L := by
  obtain ⟨e, he, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨mem_listVertices.2 ⟨e, he, Or.inl h1⟩, mem_listVertices.2 ⟨e, he, Or.inr h2⟩⟩
  · exact ⟨mem_listVertices.2 ⟨e, he, Or.inr h1⟩, mem_listVertices.2 ⟨e, he, Or.inl h2⟩⟩

theorem R_mem {L : List ActiveEdge} {a b : ℕ} (h : Relation.ReflTransGen (listAdj L) a b) :
    a = b ∨ (a ∈ listVertices L ∧ b ∈ listVertices L) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    have := listAdj_mem hbc
    rcases ih with h | h
    · subst h; exact Or.inr this
    · exact Or.inr ⟨h.1, this.2⟩

theorem listAdj_symm {L : List ActiveEdge} {a b : ℕ} (h : listAdj L a b) : listAdj L b a := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_⟩
  unfold ActiveEdge.Joins at *; tauto

theorem R_symm' {L : List ActiveEdge} {a b : ℕ} (h : Relation.ReflTransGen (listAdj L) a b) :
    Relation.ReflTransGen (listAdj L) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (listAdj_symm hbc) ih

theorem analyze_facts (L : List ActiveEdge) :
    CostAdditive (analyze L) ∧
      (runCharged (analyze L)).2 ≤ 18 * (L.length + 1) ∧
      ((runCharged (analyze L)).1.cyclic = true ↔ ListCyclic L) ∧
      (runCharged (analyze L)).1.vertices = (listVertices L).card ∧
      (∀ x, (runCharged (analyze L)).1.mark x ≠ 0 ↔ x ∈ listVertices L) ∧
      (∀ x y, representative (runCharged (analyze L)).1.mark x =
          representative (runCharged (analyze L)).1.mark y ↔
        Relation.ReflTransGen (listAdj L) x y) ∧
      (∀ x ∈ listVertices L, representative (runCharged (analyze L)).1.mark x ∈ listVertices L) ∧
      (∀ x, representative (runCharged (analyze L)).1.mark
          (representative (runCharged (analyze L)).1.mark x) =
        representative (runCharged (analyze L)).1.mark x) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := buildAdj_spec L (fun _ => []) []
  set A := (runCharged (buildAdj L (fun _ => []) [])).1 with hA
  set V := listVertices L with hV
  have hca4 : ∀ (m : ℕ) (p : (ℕ → List ℕ) × List ℕ), CostAdditive (do
      let __x ← scanRoots (2 * m + 2) p.1 p.2 (fun _ => 0)
      pure (⟨__x.1, __x.2.1, __x.2.2, decide (__x.2.1 - __x.2.2 < m)⟩ : Analysis) :
      Charged Analysis) :=
    fun m p => ca_bind (scan_ca _ _ _ _) (fun _ => ca_pure _)
  have hca5 : ∀ m : ℕ, CostAdditive (do
      let __x ← buildAdj L (fun _ => []) []
      let __x_1 ← scanRoots (2 * m + 2) __x.1 __x.2 (fun _ => 0)
      pure (⟨__x_1.1, __x_1.2.1, __x_1.2.2, decide (__x_1.2.1 - __x_1.2.2 < m)⟩ : Analysis) :
      Charged Analysis) :=
    fun m => ca_bind b1 (hca4 m)
  have hca : CostAdditive (analyze L) := by
    unfold analyze
    exact ca_bind ca_tick (fun _ => ca_bind (cLength_spec L).1 hca5)
  have hrun : runCharged (analyze L) =
      (⟨(runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0))).1.1,
        (runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0))).1.2.1,
        (runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0))).1.2.2,
        decide ((runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0))).1.2.1 -
          (runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0))).1.2.2 < L.length)⟩,
        1 + ((L.length + 1) + ((L.length + 1) +
          (runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0))).2))) := by
    unfold analyze
    rw [run_tick_bind _ (fun _ => ca_bind (cLength_spec L).1 hca5), run_bind hca5,
      (cLength_spec L).2]
    simp only
    rw [run_bind (hca4 _), b2, run_bind (fun _ => ca_pure _), run_pure]
    rfl
  set S := runCharged (scanRoots (2 * L.length + 2) A.1 A.2 (fun _ => 0)) with hS
  rw [hrun]
  have hadjiff : ∀ x y, y ∈ A.1 x ↔ listAdj L x y := by intro x y; rw [b3]; simp
  have hD : ∀ x y, y ∈ A.1 x → y ∈ V := fun x y h => (listAdj_mem ((hadjiff x y).1 h)).2
  have hsym : ∀ x y, y ∈ A.1 x → x ∈ A.1 y :=
    fun x y h => (hadjiff y x).2 (listAdj_symm ((hadjiff x y).1 h))
  have hsumV : ∑ x ∈ V, (A.1 x).length = 2 * L.length := by rw [b6 V subset_rfl]; simp
  have hbud : 1 + ∑ x ∈ V, (A.1 x).length ≤ 2 * L.length + 2 := by omega
  have hroots : ∀ r ∈ A.2, r ∈ V := by
    intro r hr
    rcases (b4 r).1 hr with h | h
    · simp at h
    · exact h
  have hI0 : Inv A.1 V (fun _ => 0) :=
    ⟨fun x h => absurd rfl h, fun _ _ _ => rfl, fun x h => absurd rfl h⟩
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ :=
    scan_spec A.1 V (2 * L.length + 2) hD hsym hbud A.2 (fun _ => 0) hroots hI0
  rw [← hS] at s1 s2 s3 s4 s5 s6
  have hconn : ∀ x y, conn A.1 x y ↔ Relation.ReflTransGen (listAdj L) x y := by
    have : (fun a b => b ∈ A.1 a) = listAdj L := by
      funext a b; exact propext (hadjiff a b)
    intro x y; unfold conn; rw [this]
  have hmark : ∀ x, S.1.1 x ≠ 0 ↔ x ∈ V :=
    fun x => ⟨s1.i1 x, fun hx => s3 x ((b4 x).2 (Or.inr hx))⟩
  have hfiltV : V.filter (fun x => S.1.1 x ≠ 0) = V :=
    Finset.filter_true_of_mem (fun x hx => (hmark x).2 hx)
  have hnv : S.1.2.1 = V.card := by rw [hfiltV] at s4; simpa using s4
  have hnc : S.1.2.2 = (V.image S.1.1).card := by rw [hfiltV] at s5; simpa using s5
  have hφ : ∀ x ∈ V, ∀ y ∈ V, S.1.1 x = S.1.1 y ↔ Relation.ReflTransGen (listAdj L) x y := by
    intro x hx y hy
    constructor
    · intro hxy
      have h1 := (hconn _ _).1 (s1.i3 x ((hmark x).2 hx))
      have h2 := (hconn _ _).1 (s1.i3 y ((hmark y).2 hy))
      rw [hxy] at h1
      exact (R_symm' h1).trans h2
    · intro h; exact s1.i2 x y ((hconn x y).2 h)
  have hrank := analyze_spec_rank L S.1.1 hφ
  have hroot : ∀ x ∈ V, S.1.1 x - 1 ∈ V := by
    intro x hx
    rcases R_mem ((hconn _ _).1 (s1.i3 x ((hmark x).2 hx))) with h | h
    · rw [h]; exact hx
    · exact h.1
  have hrep : ∀ x, representative S.1.1 x = if x ∈ V then S.1.1 x - 1 else x := by
    intro x
    unfold representative
    by_cases hx : x ∈ V
    · rw [if_pos hx, if_neg ((hmark x).2 hx)]
    · rw [if_neg hx, if_pos (by by_contra h; exact hx ((hmark x).1 h))]
  have hVcard : V.card ≤ 2 * L.length := by
    have := List.toFinset_card_le (L.map ActiveEdge.u ++ L.map ActiveEdge.v)
    simp only [List.length_append, List.length_map] at this
    rw [hV]; unfold listVertices; omega
  have hW0 : W A.1 V (fun _ => 0) = 2 * (2 * L.length) + 3 * V.card := by
    unfold W
    rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.sum_add_distrib, ← Finset.mul_sum, hsumV]
    simp [mul_comm]
  refine ⟨hca, ?_, ?_, hnv, hmark, ?_, ?_, ?_⟩
  · simp only
    rw [b5, hW0] at s6
    simp only [List.length_nil, zero_add] at s6
    omega
  · simp only [decide_eq_true_iff]
    rw [hnv, hnc, hrank]
  · intro x y
    simp only
    rw [hrep x, hrep y]
    by_cases hx : x ∈ V <;> by_cases hy : y ∈ V
    · rw [if_pos hx, if_pos hy, ← hφ x hx y hy]
      have := (hmark x).2 hx; have := (hmark y).2 hy
      omega
    · rw [if_pos hx, if_neg hy]
      constructor
      · intro h; exact absurd (h ▸ hroot x hx) hy
      · intro h
        rcases R_mem h with h1 | h1
        · exact absurd (h1 ▸ hx) hy
        · exact absurd h1.2 hy
    · rw [if_neg hx, if_pos hy]
      constructor
      · intro h; exact absurd (h ▸ hroot y hy) hx
      · intro h
        rcases R_mem h with h1 | h1
        · exact absurd (h1 ▸ hy) hx
        · exact absurd h1.1 hx
    · rw [if_neg hx, if_neg hy]
      constructor
      · rintro rfl; exact Relation.ReflTransGen.refl
      · intro h
        rcases R_mem h with h1 | h1
        · exact h1
        · exact absurd h1.1 hx
  · intro x hx
    simp only
    rw [hrep x, if_pos hx]
    exact hroot x hx
  · intro x
    simp only
    by_cases hx : x ∈ V
    · rw [hrep x, if_pos hx, hrep, if_pos (hroot x hx)]
      have hc := s1.i3 x ((hmark x).2 hx)
      rw [s1.i2 _ _ hc]
    · rw [hrep x, if_neg hx, hrep, if_neg hx]


end AnalyzeDFS
end GirthFiltering.RandomFiltering

open GirthFiltering.RandomFiltering in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ L : List ActiveEdge,
      CostAdditive (analyze L) ∧
      ((runCharged (analyze L)).2 : ℝ) ≤ C * (L.length + 1 : ℕ) ∧
      ((runCharged (analyze L)).1.cyclic = true ↔ ListCyclic L) ∧
      (runCharged (analyze L)).1.vertices = (listVertices L).card ∧
      (∀ x, (runCharged (analyze L)).1.mark x ≠ 0 ↔ x ∈ listVertices L) ∧
      (∀ x y, representative (runCharged (analyze L)).1.mark x =
          representative (runCharged (analyze L)).1.mark y ↔
        Relation.ReflTransGen (listAdj L) x y) ∧
      (∀ x ∈ listVertices L, representative (runCharged (analyze L)).1.mark x ∈ listVertices L) ∧
      (∀ x, representative (runCharged (analyze L)).1.mark
          (representative (runCharged (analyze L)).1.mark x) =
        representative (runCharged (analyze L)).1.mark x) := by
  refine ⟨18, by norm_num, fun L => ?_⟩
  obtain ⟨h1, h2, h3⟩ := AnalyzeDFS.analyze_facts L
  refine ⟨h1, ?_, h3⟩
  exact_mod_cast h2
