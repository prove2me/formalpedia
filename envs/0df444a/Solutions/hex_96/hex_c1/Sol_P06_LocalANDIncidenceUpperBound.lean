-- Prove2me | solution 1 for P06_LocalANDIncidenceUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:48:44.522513+00:00
-- url     : https://prove2.me/submissions/f930db68-2fb7-4a51-8b9e-27edfd703273

import Definitions.hex_91.hex_65.Def_P06_LocalANDIncidenceModel
import Mathlib.Tactic.FinCases


namespace PairLocal.Decomp
open SimpleGraph Relation Finset TreewidthEncoding ANDEncodingTreewidth MarkedIncidence

variable {I J X : Type*}

def Running (P : SimpleGraph I) (f : I → Finset X) : Prop :=
  ∀ x a b, x ∈ f a → x ∈ f b →
    ReflTransGen (fun p q => P.Adj p q ∧ x ∈ f p ∧ x ∈ f q) a b

/-- Add one pendant node per index, allowing any number of leaves per parent. -/
theorem pendants [Fintype I] [Fintype J] {P : SimpleGraph I} (hp : P.IsTree)
    (parent : J → I) : ∃ H : SimpleGraph (I ⊕ J), H.IsTree ∧
    (∀ a b, P.Adj a b → H.Adj (.inl a) (.inl b)) ∧
    ∀ j, H.Adj (.inl (parent j)) (.inr j) := by
  classical
  let l : I → I ⊕ J := Sum.inl
  let r : J → I ⊕ J := Sum.inr
  let A := P.edgeFinset.image (Sym2.map l)
  let B := univ.image (fun j => s(l (parent j), r j))
  let H := fromEdgeSet ((A ∪ B : Finset _) : Set (Sym2 (I ⊕ J)))
  have old : ∀ a b, P.Adj a b → H.Adj (l a) (l b) := by
    intro a b h
    refine (fromEdgeSet_adj _).2 ⟨mem_union_left _ ?_, fun e => h.ne (Sum.inl.inj e)⟩
    exact mem_image.mpr ⟨s(a,b), mem_edgeFinset.mpr h, rfl⟩
  have link : ∀ j, H.Adj (l (parent j)) (r j) := by
    intro j
    exact (fromEdgeSet_adj _).2 ⟨mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩),
      by simp [l,r]⟩
  refine ⟨H, ?_, old, link⟩
  obtain ⟨i⟩ := hp.connected.nonempty
  have base : ∀ a, H.Reachable (l i) (l a) := fun a =>
    (reachable_iff_reflTransGen ..).2 (ReflTransGen.lift (p := H.Adj) l old i a
      ((reachable_iff_reflTransGen ..).1 (hp.connected i a)))
  have reach : ∀ a, H.Reachable (l i) a := by
    rintro (a|j)
    · exact base a
    · exact (base _).trans (link j).reachable
  have : Nonempty (I ⊕ J) := ⟨l i⟩
  have hc : H.Connected := ⟨fun x y => (reach x).symm.trans (reach y)⟩
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have sub : H.edgeFinset ⊆ A ∪ B := by
    intro e he
    have hm := mem_edgeFinset.mp he
    rw [show H = fromEdgeSet ((A ∪ B : Finset _) : Set _) from rfl, edgeSet_fromEdgeSet] at hm
    exact hm.1
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_sum]
  have ha : A.card ≤ P.edgeFinset.card := card_image_le
  have hb : B.card ≤ Fintype.card J := card_image_le.trans (le_of_eq card_univ)
  have := (card_le_card sub).trans (card_union_le A B)
  have := hp.card_edgeFinset
  omega

/-- A new bag adds one private vertex to a subset of its parent bag. -/
theorem extend [Fintype I] [Fintype J] {P : SimpleGraph I} (hp : P.IsTree)
    {f : I → Finset X} (hf : Running P f) (parent : J → I) (g : J → Finset X)
    (fresh : J → X) (inj : Function.Injective fresh)
    (absent : ∀ j a, fresh j ∉ f a)
    (inside : ∀ j x, x ∈ g j → x = fresh j ∨ x ∈ f (parent j)) :
    ∃ H : SimpleGraph (I ⊕ J), H.IsTree ∧ Running H (Sum.elim f g) := by
  obtain ⟨H, ht, old, link⟩ := pendants hp parent
  refine ⟨H, ht, ?_⟩
  intro x
  let F : I ⊕ J → Finset X := Sum.elim f g
  let R := fun a b => H.Adj a b ∧ x ∈ F a ∧ x ∈ F b
  have left : ∀ a b, x ∈ f a → x ∈ f b → ReflTransGen R (.inl a) (.inl b) :=
    fun a b ha hb => ReflTransGen.lift (p := R) (r := fun i j => P.Adj i j ∧ x ∈ f i ∧ x ∈ f j)
      Sum.inl (fun i j h => ⟨old i j h.1, h.2⟩) a b (hf x a b ha hb)
  by_cases new : ∃ j, x = fresh j
  · obtain ⟨j,rfl⟩ := new
    have unique : ∀ a, fresh j ∈ F a → a = .inr j := by
      rintro (a|b) h
      · exact (absent j a h).elim
      · exact congrArg Sum.inr (inj ((inside b _ h).resolve_right (absent j _))).symm
    intro a b ha hb
    rw [unique a ha, unique b hb]
  have up : ∀ j, x ∈ g j → x ∈ f (parent j) := fun j h =>
    (inside j x h).resolve_left (fun e => new ⟨j,e⟩)
  rintro (a|a) (b|b) ha hb
  · exact left a b ha hb
  · exact (left a _ ha (up b hb)).tail ⟨link b, up b hb, hb⟩
  · exact (left _ b (up a ha) hb).head ⟨(link a).symm, ha, up a ha⟩
  · exact ((left _ _ (up a ha) (up b hb)).head ⟨(link a).symm, ha, up a ha⟩).tail
      ⟨link b, up b hb, hb⟩

/-- Reindex the finite node set in universe zero, without restricting the input universes. -/
theorem smallIndex [DecidableEq X] [Fintype I] [DecidableEq I] {G : SimpleGraph X}
    (D : FiniteTreeDecomposition G I) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (D' : FiniteTreeDecomposition G T), D'.width ≤ D.width := by
  let e := Fintype.equivFin I
  let H := D.tree.comap e.symm
  let f := D.bags ∘ e.symm
  refine ⟨Fin (Fintype.card I), inferInstance, inferInstance,
    ⟨H, (SimpleGraph.Iso.comap e.symm D.tree).isTree_iff.mpr D.isTree, f, D.width,
      fun i => D.bag_bound _, ?_, ?_, ?_⟩, le_rfl⟩
  · intro x
    obtain ⟨i,h⟩ := D.coversVertices x
    exact ⟨e i, by simpa [f] using h⟩
  · intro x y h
    obtain ⟨i,hx,hy⟩ := D.coversEdges h
    exact ⟨e i, by simpa [f] using hx, by simpa [f] using hy⟩
  · intro x a b ha hb
    let R := fun i j => H.Adj i j ∧ x ∈ f i ∧ x ∈ f j
    have step : ∀ i j, D.tree.Adj i j ∧ x ∈ D.bags i ∧ x ∈ D.bags j → R (e i) (e j) := by
      intro i j h
      simpa [R, H, f, comap_adj] using h
    have p := ReflTransGen.lift (p := R) e step (e.symm a) (e.symm b)
      (D.runningIntersection x _ _ ha hb)
    change ReflTransGen R (e (e.symm a)) (e (e.symm b)) at p
    simpa only [Equiv.apply_symm_apply] using p

variable {V E : Type*}

theorem incident_port (s t : E → V) (c : E × Fin 3) (x : V ⊕ E)
    (h : ActualIncidenceSplit.Incidence (clauses s t) c x) :
    x = inputPort (s c.1) ∨ x = inputPort (t c.1) ∨ x = outputPort c.1 := by
  obtain ⟨b,h⟩ := h
  simp only [clauses] at h
  split_ifs at h <;> simp at h <;> tauto

theorem widthBound : PairLocal.WidthBound := by
  intro V E T _ _ _ _ _ _ s t D
  classical
  let X := (V ⊕ E) ⊕ (E × Fin 3)
  let inp : V → X := fun v => .inl (inputPort v)
  let out : E → X := fun e => .inl (outputPort e)
  let tag : E × Fin 3 → X := Sum.inr
  let base := fun i => (D.bags i).image inp
  let hub := fun e => ({out e, inp (s e), inp (t e)} : Finset X)
  let leaf := fun c => insert (tag c) (hub c.1)
  have co : ∀ e, ∃ i, s e ∈ D.bags i ∧ t e ∈ D.bags i := by
    intro e
    by_cases eq : s e = t e
    · obtain ⟨i, h⟩ := D.coversVertices (s e)
      exact ⟨i, h, eq ▸ h⟩
    · exact D.coversEdges ⟨eq, e, Or.inl ⟨rfl, rfl⟩⟩
  choose parent source target using co
  have baseRun : Running D.tree base := by
    intro x a b ha hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    have h : v ∈ D.bags b := by simpa [base, inp, inputPort, X] using hb
    exact ReflTransGen.lift (p := fun i j => D.tree.Adj i j ∧ inp v ∈ base i ∧ inp v ∈ base j)
      (r := fun i j => D.tree.Adj i j ∧ v ∈ D.bags i ∧ v ∈ D.bags j) id
      (fun _ _ h => ⟨h.1, mem_image_of_mem inp h.2.1, mem_image_of_mem inp h.2.2⟩)
      a b (D.runningIntersection v a b hv h)
  have inside : ∀ e x, x ∈ hub e → x = out e ∨ x ∈ base (parent e) := by
    intro e x hx
    simp only [hub, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (mem_image_of_mem inp (source e))
    · exact .inr (mem_image_of_mem inp (target e))
  obtain ⟨P, hp, pr⟩ := extend D.isTree baseRun parent hub out
    (fun _ _ h => Sum.inr.inj (Sum.inl.inj h))
    (by intro e i; simp [base, inp, out, inputPort, outputPort, X]) inside
  let owner : E × Fin 3 → T ⊕ E := fun c => .inr c.1
  obtain ⟨H, ht, hr⟩ := extend hp pr owner leaf tag (fun _ _ h => Sum.inr.inj h)
    (by rintro c (i|e) <;> simp [tag, base, inp, out, hub, X])
    (fun c _ h => mem_insert.mp h)
  let F := Sum.elim (Sum.elim base hub) leaf
  have hubCard : ∀ e, (hub e).card ≤ 3 := by
    intro e
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))
  have cover : ∀ x, ∃ i, x ∈ F i := by
    rintro ((v|e)|c)
    · obtain ⟨i,hi⟩ := D.coversVertices v
      exact ⟨.inl (.inl i), mem_image_of_mem inp hi⟩
    · exact ⟨.inl (.inr e), mem_insert_self ..⟩
    · exact ⟨.inr c, mem_insert_self ..⟩
  have port : ∀ c x, ActualIncidenceSplit.Incidence (clauses s t) c x →
      Sum.inl x ∈ leaf c := by
    intro c x h
    apply mem_insert_of_mem
    rcases incident_port s t c x h with rfl|rfl|rfl <;> simp [hub, inp, out]
  have edges : ∀ ⦃x y⦄, (occurrenceGraph (clauses s t)).Adj x y →
      ∃ i, x ∈ F i ∧ y ∈ F i := by
    rintro (x|c) (y|d) h
    · cases h
    · exact ⟨.inr d, port d x h, mem_insert_self ..⟩
    · exact ⟨.inr c, mem_insert_self .., port c y h⟩
    · cases h
  have bound : ∀ i, (F i).card ≤ max D.width 3 + 1 := by
    rintro ((i|e)|c)
    · exact card_image_le.trans ((D.bag_bound i).trans (Nat.succ_le_succ (le_max_left ..)))
    · exact (hubCard e).trans (by omega)
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((hubCard c.1).trans (le_max_right ..)))
  exact smallIndex (G := occurrenceGraph (clauses s t))
    ⟨H, ht, F, max D.width 3, bound, cover, edges, hr⟩

end PairLocal.Decomp


open PairLocal TreewidthEncoding

theorem PairLocal.encodingExact : PairLocal.Exact := by
  intro V E s t
  refine ⟨fun _ _ h => Sum.inl.inj h, fun _ _ h => Sum.inr.inj h, ?_⟩
  intro input output
  constructor
  · rintro ⟨a, sat, hi, ho⟩ e
    have h₀ := sat (e, 0)
    have h₁ := sat (e, 1)
    have h₂ := sat (e, 2)
    simp [clauses, clauseSatisfied, hi, ho] at h₀ h₁ h₂
    cases hx : input (s e) <;> cases hy : input (t e) <;> cases hz : output e <;>
      simp [hx, hy, hz] at h₀ h₁ h₂ ⊢
  · intro hand
    refine ⟨Sum.elim input output, ?_, fun _ => rfl, fun _ => rfl⟩
    rintro ⟨e, j⟩
    fin_cases j <;> cases hx : input (s e) <;> cases hy : input (t e) <;>
      simp [clauses, clauseSatisfied, inputPort, outputPort, hand, hx, hy]


theorem solution : PairLocal.Statement :=
  ⟨PairLocal.encodingExact, PairLocal.Decomp.widthBound⟩

#print axioms solution
