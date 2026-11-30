-- Prove2me | solution 1 for AgnosticTNS.Aux.MS.contraction_seq_of_line_graph_td
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:11.413131+00:00
-- url     : https://prove2.me/submissions/3f57742f-20cf-4805-9048-de5ead3fb219

import Mathlib
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.MSpf

section Tree
variable {ι : Type} {T : SimpleGraph ι}

lemma tri (hT : T.IsTree) (a b c : ι) : T.dist a c ≤ T.dist a b + T.dist b c :=
  hT.connected.dist_triangle

lemma dist_zero_iff (hT : T.IsTree) {a b : ι} : T.dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h with h | h
    · exact h
    · exact absurd (hT.connected.preconnected a b) h
  · rintro rfl; exact SimpleGraph.dist_self

lemma dist_adj {a b : ι} (h : T.Adj a b) : T.dist a b = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma exists_pen (hT : T.IsTree) {a u : ι} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ w, T.Adj w u ∧ T.dist a w = m := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a u
  cases hr : p.reverse with
  | nil => simp at h
  | cons hadj rest =>
    rename_i w
    have hlen : rest.length + 1 = m + 1 := by
      have := congrArg SimpleGraph.Walk.length hr
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    have h1 : T.dist a w ≤ m := by
      rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le rest; omega
    have h2 := tri hT a w u
    rw [SimpleGraph.dist_comm (u := w), dist_adj hadj] at h2
    exact ⟨w, hadj.symm, by omega⟩

lemma dist_ne_of_adj (hT : T.IsTree) (ℓ : ι) {u w : ι} (h : T.Adj u w) :
    T.dist ℓ u ≠ T.dist ℓ w := by
  intro heq
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist ℓ u
  have pp := p.isPath_of_length_eq_dist hp
  by_cases hw : w ∈ p.support
  · have hlt := p.length_takeUntil_lt_length hw h.ne.symm
    have := SimpleGraph.dist_le (p.takeUntil w hw)
    omega
  · have hq := pp.concat hw h
    obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w
    have pp2 := p2.isPath_of_length_eq_dist hp2
    have := (hT.isAcyclic.subsingleton_path ℓ w).elim ⟨_, hq⟩ ⟨_, pp2⟩
    have hl := congrArg (fun q : T.Path ℓ w => q.1.length) this
    simp only [SimpleGraph.Walk.length_concat] at hl
    omega

lemma parent_unique' (hT : T.IsTree) (ℓ : ι) {u w1 w2 : ι} (h1 : T.Adj w1 u)
    (h2 : T.Adj w2 u) (e1 : T.dist ℓ w1 + 1 = T.dist ℓ u) (e2 : T.dist ℓ w2 + 1 = T.dist ℓ u) :
    w1 = w2 := by
  obtain ⟨p1, hp1⟩ := hT.connected.exists_walk_length_eq_dist ℓ w1
  obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w2
  have nu1 : u ∉ p1.support := by
    intro hu
    have := SimpleGraph.dist_le (p1.takeUntil u hu)
    have := p1.length_takeUntil_le_length hu
    omega
  have nu2 : u ∉ p2.support := by
    intro hu
    have := SimpleGraph.dist_le (p2.takeUntil u hu)
    have := p2.length_takeUntil_le_length hu
    omega
  have q1 := (p1.isPath_of_length_eq_dist hp1).concat nu1 h1
  have q2 := (p2.isPath_of_length_eq_dist hp2).concat nu2 h2
  have := (hT.isAcyclic.subsingleton_path ℓ u).elim ⟨_, q1⟩ ⟨_, q2⟩
  have he : p1.concat h1 = p2.concat h2 := congrArg Subtype.val this
  obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj he
  exact hv

/-- an edge leaving the subtree of `v` is the edge from `v` to its parent -/
lemma cut_edge (hT : T.IsTree) (ℓ v : ι) {u w : ι}
    (hu : T.dist ℓ u = T.dist ℓ v + T.dist v u) (hw : ¬ T.dist ℓ w = T.dist ℓ v + T.dist v w)
    (h : T.Adj u w) : u = v ∧ T.dist ℓ w + 1 = T.dist ℓ v := by
  have hne := dist_ne_of_adj hT ℓ h
  rcases SimpleGraph.Adj.diff_dist_adj (u := ℓ) h with e | e | e
  · exact absurd e.symm hne
  · exfalso; apply hw
    have := tri hT ℓ v w
    have := tri hT v u w
    rw [dist_adj h] at this
    omega
  · have e' : T.dist ℓ w + 1 = T.dist ℓ u := by
      rcases Nat.eq_zero_or_pos (T.dist ℓ u) with h0 | h0
      · exact absurd (by omega) hne
      · omega
    by_cases huv : u = v
    · subst huv; exact ⟨rfl, e'⟩
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, T.dist v u = m + 1 := by
        rcases Nat.exists_eq_succ_of_ne_zero (fun h0 => huv ((dist_zero_iff hT).1 h0).symm) with
          ⟨m, hm⟩
        exact ⟨m, hm⟩
      obtain ⟨w', hw', hdw'⟩ := exists_pen hT hm
      have t1 := tri hT ℓ v w'
      have t2 := tri hT ℓ w' u
      rw [dist_adj hw'] at t2
      have e2 : T.dist ℓ w' + 1 = T.dist ℓ u := by omega
      have := parent_unique' hT ℓ hw' h.symm e2 e'
      subst this
      apply hw; omega

/-- `sub r t y`: `y` lies in the subtree of `t` when rooted at `r` -/
def sub (T : SimpleGraph ι) (r t y : ι) : Prop := T.dist r y = T.dist r t + T.dist t y

lemma sub_self (r t : ι) : sub T r t t := by simp [sub, SimpleGraph.dist_self]

lemma walk_stay (hT : T.IsTree) (r t : ι) : ∀ {a b : ι} (p : T.Walk a b),
    (∀ x ∈ p.support, T.dist r t ≤ T.dist r x) → sub T r t a → sub T r t b := by
  intro a b p
  induction p with
  | nil => intro _ h; exact h
  | cons h q ih =>
    intro hd ha
    rename_i x y z
    apply ih (fun w hw => hd w (List.mem_cons_of_mem _ hw))
    by_contra hy
    obtain ⟨-, h2⟩ := cut_edge hT r t ha hy h
    have := hd y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q))
    omega

lemma walk_hit (hT : T.IsTree) (r t : ι) : ∀ {a b : ι} (p : T.Walk a b),
    sub T r t a → ¬ sub T r t b → t ∈ p.support := by
  intro a b p
  induction p with
  | nil => intro h1 h2; exact absurd h1 h2
  | cons h q ih =>
    intro ha hb
    rename_i x y z
    by_cases hy : sub T r t y
    · exact List.mem_cons_of_mem _ (ih hy hb)
    · obtain ⟨h1, -⟩ := cut_edge hT r t ha hy h
      rw [SimpleGraph.Walk.support_cons, ← h1]; exact List.mem_cons_self

lemma induce_walk {X : Set ι} (hX : (T.induce X).Preconnected) {i y : ι} (hi : i ∈ X) (hy : y ∈ X) :
    ∃ p : T.Walk i y, ∀ x ∈ p.support, x ∈ X := by
  obtain ⟨p⟩ := hX ⟨i, hi⟩ ⟨y, hy⟩
  let q := p.map (SimpleGraph.Embedding.induce X).toHom
  have hq : ∀ z ∈ q.support, z ∈ X := by
    intro z hz
    simp only [q, SimpleGraph.Walk.support_map] at hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    exact w.2
  exact ⟨q, hq⟩

lemma conn_stay (hT : T.IsTree) (r t : ι) {X : Set ι} (hX : (T.induce X).Preconnected)
    {i : ι} (hi : i ∈ X) (hti : sub T r t i) (hd : ∀ x ∈ X, T.dist r t ≤ T.dist r x) :
    ∀ y ∈ X, sub T r t y := by
  intro y hy
  obtain ⟨p, hp⟩ := induce_walk hX hi hy
  exact walk_stay hT r t p (fun x hx => hd x (hp x hx)) hti

lemma conn_hit (hT : T.IsTree) (r t : ι) {X : Set ι} (hX : (T.induce X).Preconnected)
    {i y : ι} (hi : i ∈ X) (hti : sub T r t i) (hy : y ∈ X) (hty : ¬ sub T r t y) : t ∈ X := by
  obtain ⟨p, hp⟩ := induce_walk hX hi hy
  exact hp t (walk_hit hT r t p hti hty)

end Tree

section Bags
variable {n : ℕ} {ι : Type} (T : SimpleGraph ι) (B : ι → Finset (Sym2 (Fin n)))

noncomputable def mm (r : ι) (g : Sym2 (Fin n)) : ℕ := sInf {d | ∃ i, g ∈ B i ∧ T.dist r i = d}

lemma mm_le (r : ι) {g : Sym2 (Fin n)} {i : ι} (h : g ∈ B i) : mm T B r g ≤ T.dist r i :=
  Nat.sInf_le ⟨i, h, rfl⟩

lemma mm_spec (r : ι) {g : Sym2 (Fin n)} (h : ∃ i, g ∈ B i) :
    ∃ i, g ∈ B i ∧ T.dist r i = mm T B r g := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, hd⟩ := Nat.sInf_mem (s := {d | ∃ i, g ∈ B i ∧ T.dist r i = d}) ⟨_, i, hi, rfl⟩
  exact ⟨j, hj, hd⟩

variable {T B}

lemma inc (hT : T.IsTree) (r t : ι) {e g : Sym2 (Fin n)} (hdt : T.dist r t = mm T B r e)
    (hcg : (T.induce {i | g ∈ B i}).Connected) (hm : mm T B r e ≤ mm T B r g)
    {i : ι} (hi : g ∈ B i) (hti : sub T r t i) : ∀ j, g ∈ B j → sub T r t j := by
  intro j hj
  exact conn_stay hT r t hcg.preconnected (X := {i | g ∈ B i}) hi hti
    (fun x hx => hdt ▸ le_trans hm (mm_le T B r hx)) j hj

lemma fin_mem (hT : T.IsTree) (r t : ι) {e f : Sym2 (Fin n)} (hdt : T.dist r t = mm T B r e)
    (hcf : (T.induce {i | f ∈ B i}).Connected) (hm : mm T B r f ≤ mm T B r e)
    {i : ι} (hi : f ∈ B i) (hti : sub T r t i) : f ∈ B t := by
  obtain ⟨s, hs, hds⟩ := mm_spec T B r ⟨i, hi⟩
  by_cases hts : sub T r t s
  · unfold sub at hts
    have h0 : T.dist t s = 0 := by omega
    rw [dist_zero_iff hT] at h0
    rw [h0]; exact hs
  · exact conn_hit hT r t hcf.preconnected (X := {i | f ∈ B i}) hi hti hs hts

lemma chain (hT : T.IsTree) (G : SimpleGraph (Fin n)) (r t : ι) {e : Sym2 (Fin n)}
    (hdt : T.dist r t = mm T B r e)
    (hadj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i)
    (hconn : ∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected)
    (S' : Finset (Sym2 (Fin n))) (hS'E : S' ⊆ G.edgeFinset)
    (hmS : ∀ g ∈ S', mm T B r e ≤ mm T B r g) :
    ∀ {a b : Fin n} (p : (SimpleGraph.fromEdgeSet (S' : Set (Sym2 (Fin n)))).Walk a b)
      (g0 : Sym2 (Fin n)), g0 ∈ G.edgeFinset → a ∈ g0 → (∀ j, g0 ∈ B j → sub T r t j) →
      ∃ g ∈ G.edgeFinset, b ∈ g ∧ ∀ j, g ∈ B j → sub T r t j := by
  intro a b p
  induction p with
  | nil => intro g0 hg0 ha h0; exact ⟨g0, hg0, ha, h0⟩
  | cons h q ih =>
    intro g0 hg0 ha h0
    rename_i x y z
    rw [SimpleGraph.fromEdgeSet_adj] at h
    have hg1 : s(x, y) ∈ G.edgeFinset := hS'E h.1
    obtain ⟨i, hi0, hi1⟩ := hadj g0 hg0 s(x, y) hg1 ⟨x, ha, Sym2.mem_mk_left x y⟩
    have h1 := inc hT r t hdt (hconn _ hg1) (hmS _ h.1) hi1 (h0 i hi0)
    exact ih s(x, y) hg1 (Sym2.mem_mk_right x y) h1

end Bags

section Parts
variable {n : ℕ}

def mergeP (P : Finset (Finset (Fin n))) (s : Finset (Fin n) × Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert (s.1 ∪ s.2) ((P.erase s.1).erase s.2)

lemma contrParts_append (steps : List (Finset (Fin n) × Finset (Fin n)))
    (s : Finset (Fin n) × Finset (Fin n)) :
    contrParts (steps ++ [s]) = mergeP (contrParts steps) s := by
  unfold contrParts
  rw [List.foldl_append]
  rfl

structure IsPart (P : Finset (Finset (Fin n))) : Prop where
  ne : ∀ X ∈ P, X.Nonempty
  disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  cover : ∀ v, ∃ X ∈ P, v ∈ X

lemma isPart_init : IsPart (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX; simp only [Finset.mem_image] at hX; obtain ⟨v, _, rfl⟩ := hX; simp
  · intro X hX Y hY hXY
    simp only [Finset.mem_image] at hX hY
    obtain ⟨v, _, rfl⟩ := hX; obtain ⟨w, _, rfl⟩ := hY
    simp only [Finset.disjoint_singleton]
    intro h; exact hXY (by rw [h])
  · intro v; exact ⟨{v}, by simp, by simp⟩

lemma eq_of_mem_inter {P : Finset (Finset (Fin n))} (hP : IsPart P) {X Y : Finset (Fin n)}
    (hX : X ∈ P) (hY : Y ∈ P) (h : (X ∩ Y).Nonempty) : X = Y := by
  by_contra hne
  have := hP.disj X hX Y hY hne
  rw [Finset.disjoint_iff_inter_eq_empty] at this
  rw [this] at h; simp at h

lemma isPart_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) : IsPart (mergeP P (A, B)) := by
  unfold mergeP
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · exact (hP.ne A hA).mono Finset.subset_union_left
    · exact hP.ne X hX
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
    have key : ∀ Z, Z ≠ B → Z ≠ A → Z ∈ P → Disjoint (A ∪ B) Z := by
      intro Z h1 h2 hZ
      rw [Finset.disjoint_union_left]
      exact ⟨hP.disj A hA Z hZ (Ne.symm h2), hP.disj B hB Z hZ (Ne.symm h1)⟩
    rcases hX with rfl | ⟨hX1, hX2, hX⟩ <;> rcases hY with rfl | ⟨hY1, hY2, hY⟩
    · exact absurd rfl hXY
    · exact key Y hY1 hY2 hY
    · exact (key X hX1 hX2 hX).symm
    · exact hP.disj X hX Y hY hXY
  · intro v
    obtain ⟨X, hX, hv⟩ := hP.cover v
    by_cases h1 : X = A
    · subst h1; exact ⟨X ∪ B, by simp, Finset.mem_union_left _ hv⟩
    by_cases h2 : X = B
    · subst h2; exact ⟨A ∪ X, by simp, Finset.mem_union_right _ hv⟩
    exact ⟨X, by simp [h1, h2, hX], hv⟩

lemma coarsen {P : Finset (Finset (Fin n))} {A B X : Finset (Fin n)} (hX : X ∈ P) :
    ∃ X' ∈ mergeP P (A, B), X ⊆ X' := by
  unfold mergeP
  by_cases h1 : X = A
  · subst h1; exact ⟨X ∪ B, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
  by_cases h2 : X = B
  · subst h2; exact ⟨A ∪ X, Finset.mem_insert_self _ _, Finset.subset_union_right⟩
  exact ⟨X, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hX⟩⟩),
    le_rfl⟩

lemma mem_merge {P : Finset (Finset (Fin n))} {A B X : Finset (Fin n)}
    (hX : X ∈ mergeP P (A, B)) : X = A ∪ B ∨ X ∈ P := by
  unfold mergeP at hX
  simp only [Finset.mem_insert, Finset.mem_erase] at hX
  rcases hX with h | ⟨_, _, h⟩
  · exact Or.inl h
  · exact Or.inr h

lemma foldr_le (k : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x ≤ k) → l.foldr max 0 ≤ k
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (foldr_le k l (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def VS (G : SimpleGraph (Fin n)) (steps : List (Finset (Fin n) × Finset (Fin n))) : Prop :=
  ∀ (k : ℕ) (hk : k < steps.length),
      steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
      steps[k].1 ≠ steps[k].2 ∧ ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, G.Adj u v

lemma VS_append {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (hvs : VS G steps) {A B : Finset (Fin n)} (hA : A ∈ contrParts steps)
    (hB : B ∈ contrParts steps) (hAB : A ≠ B) {u v : Fin n} (hu : u ∈ A) (hv : v ∈ B)
    (huv : G.Adj u v) : VS G (steps ++ [(A, B)]) := by
  intro k' hk'
  simp only [List.length_append, List.length_singleton] at hk'
  rcases Nat.lt_or_ge k' steps.length with h | h
  · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
    exact hvs k' h
  · have he : k' = steps.length := by omega
    subst he
    rw [List.getElem_concat_length rfl, List.take_append_of_le_length le_rfl, List.take_length]
    exact ⟨hA, hB, hAB, u, hu, v, hv, huv⟩

end Parts

section Build
variable {n : ℕ} {ι : Type}

lemma build (G : SimpleGraph (Fin n))
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Sym2 (Fin n))) (k : ℕ)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i)
    (hadj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i)
    (hconn : ∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ k + 1) (r : ι) :
    ∀ c, c ≤ G.edgeFinset.card → ∃ S ⊆ G.edgeFinset, S.card = c ∧
      (∀ g ∈ S, ∀ f ∈ G.edgeFinset, f ∉ S → mm T B r f ≤ mm T B r g) ∧
      ∃ steps, VS G steps ∧ (∀ s ∈ steps, (AgnosticTNS.cut G (s.1 ∪ s.2)).card ≤ k) ∧
        IsPart (contrParts steps) ∧
        (∀ X ∈ contrParts steps, ∀ x ∈ X, ∀ y ∈ X,
          (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable x y) ∧
        (∀ g ∈ S, ∃ X ∈ contrParts steps, ∀ z ∈ g, z ∈ X) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨∅, Finset.empty_subset _, rfl, fun g hg => absurd hg (Finset.notMem_empty g), [],
      fun k hk => absurd hk (by simp), fun s hs => absurd hs (by simp), ?_, ?_,
      fun g hg => absurd hg (Finset.notMem_empty g)⟩
    · show IsPart (contrParts [])
      unfold contrParts; exact isPart_init
    · intro X hX x hx y hy
      have hX' : X ∈ (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := hX
      simp only [Finset.mem_image] at hX'
      obtain ⟨v, _, rfl⟩ := hX'
      rw [Finset.mem_singleton] at hx hy
      subst hx; subst hy; rfl
  | succ c ih =>
    intro hc
    obtain ⟨S, hSE, hcard, hsep, steps, hvs, hcut, hpart, hI1, hI2⟩ := ih (by omega)
    have hRne : (G.edgeFinset \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSE]; omega
    obtain ⟨e, heR, hemax⟩ := (G.edgeFinset \ S).exists_max_image (mm T B r) hRne
    obtain ⟨heE, heS⟩ := Finset.mem_sdiff.1 heR
    set S' := insert e S with hS'
    have hS'E : S' ⊆ G.edgeFinset := Finset.insert_subset heE hSE
    have hcard' : S'.card = c + 1 := by rw [Finset.card_insert_of_notMem heS, hcard]
    have hsep' : ∀ g ∈ S', ∀ f ∈ G.edgeFinset, f ∉ S' → mm T B r f ≤ mm T B r g := by
      intro g hg f hf hfS
      have hfS0 : f ∉ S := fun h => hfS (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact hemax f (Finset.mem_sdiff.2 ⟨hf, hfS0⟩)
      · exact hsep g hg f hf hfS0
    have hmono : SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))) ≤
        SimpleGraph.fromEdgeSet (S' : Set (Sym2 (Fin n))) :=
      SimpleGraph.fromEdgeSet_mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by
      induction e using Sym2.ind with | h u v => exact ⟨u, v, rfl⟩
    have huv : G.Adj u v := by simpa using heE
    have hH : (SimpleGraph.fromEdgeSet (S' : Set (Sym2 (Fin n)))).Adj u v := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Finset.mem_insert_self _ _, huv.ne⟩
    obtain ⟨A, hA, hu⟩ := hpart.cover u
    obtain ⟨Bv, hBv, hv⟩ := hpart.cover v
    refine ⟨S', hS'E, hcard', hsep', ?_⟩
    by_cases hAB : A = Bv
    · subst hAB
      refine ⟨steps, hvs, hcut, hpart, fun X hX x hx y hy => (hI1 X hX x hx y hy).mono hmono, ?_⟩
      intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · refine ⟨A, hA, fun z hz => ?_⟩
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hu
        · exact hv
      · exact hI2 g hg
    · have hP' : contrParts (steps ++ [(A, Bv)]) = mergeP (contrParts steps) (A, Bv) :=
        contrParts_append _ _
      have hpart' : IsPart (mergeP (contrParts steps) (A, Bv)) := isPart_merge hpart hA hBv
      have hUmem : A ∪ Bv ∈ mergeP (contrParts steps) (A, Bv) := Finset.mem_insert_self _ _
      have key : ∀ z ∈ A ∪ Bv, (SimpleGraph.fromEdgeSet (S' : Set (Sym2 (Fin n)))).Reachable u z := by
        intro z hz
        rcases Finset.mem_union.1 hz with hz | hz
        · exact (hI1 A hA u hu z hz).mono hmono
        · exact hH.reachable.trans ((hI1 Bv hBv v hv z hz).mono hmono)
      have hI1' : ∀ X ∈ mergeP (contrParts steps) (A, Bv), ∀ x ∈ X, ∀ y ∈ X,
          (SimpleGraph.fromEdgeSet (S' : Set (Sym2 (Fin n)))).Reachable x y := by
        intro X hX x hx y hy
        rcases mem_merge hX with rfl | hX
        · exact (key x hx).symm.trans (key y hy)
        · exact (hI1 X hX x hx y hy).mono hmono
      have hI2' : ∀ g ∈ S', ∃ X ∈ mergeP (contrParts steps) (A, Bv), ∀ z ∈ g, z ∈ X := by
        intro g hg
        rcases Finset.mem_insert.1 hg with rfl | hg
        · refine ⟨A ∪ Bv, hUmem, fun z hz => ?_⟩
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact Finset.mem_union_left _ hu
          · exact Finset.mem_union_right _ hv
        · obtain ⟨X, hX, hgX⟩ := hI2 g hg
          obtain ⟨X', hX', hXX'⟩ := coarsen (A := A) (B := Bv) hX
          exact ⟨X', hX', fun z hz => hXX' (hgX z hz)⟩
      -- width of the new step
      have hnew : (AgnosticTNS.cut G (A ∪ Bv)).card ≤ k := by
        obtain ⟨t, het, hdt⟩ := mm_spec T B r (hcov _ heE)
        have hbase : ∀ j, s(u, v) ∈ B j → sub T r t j :=
          inc hT r t hdt (hconn _ heE) le_rfl het (sub_self r t)
        have hmS : ∀ g ∈ S', mm T B r s(u, v) ≤ mm T B r g := by
          intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact le_rfl
          · exact hsep g hg _ heE heS
        have hsubset : (AgnosticTNS.cut G (A ∪ Bv)).map
            ⟨Subtype.val, Subtype.val_injective⟩ ⊆ (B t).erase s(u, v) := by
          intro f hf
          obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.1 hf
          unfold AgnosticTNS.cut at hc0
          obtain ⟨-, x, hx, y, hy, hxy⟩ := Finset.mem_filter.1 hc0
          have hfE : c0.1 ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 c0.2
          have hne : c0.1 ≠ s(u, v) := by
            intro h
            rw [hxy] at h
            have : y ∈ s(u, v) := h ▸ Sym2.mem_mk_right x y
            rcases Sym2.mem_iff.1 this with rfl | rfl
            · exact hy (Finset.mem_union_left _ hu)
            · exact hy (Finset.mem_union_right _ hv)
          have hnS' : c0.1 ∉ S' := by
            intro h
            obtain ⟨X', hX', hz⟩ := hI2' _ h
            have hxX : x ∈ X' := hz x (by rw [hxy]; exact Sym2.mem_mk_left x y)
            have hyX : y ∈ X' := hz y (by rw [hxy]; exact Sym2.mem_mk_right x y)
            have := eq_of_mem_inter hpart' hX' hUmem ⟨x, Finset.mem_inter.2 ⟨hxX, hx⟩⟩
            exact hy (this ▸ hyX)
          have hnS : c0.1 ∉ S := fun h => hnS' (Finset.mem_insert_of_mem h)
          have hmf : mm T B r c0.1 ≤ mm T B r s(u, v) := hemax _ (Finset.mem_sdiff.2 ⟨hfE, hnS⟩)
          obtain ⟨p⟩ := hI1' _ hUmem u (Finset.mem_union_left _ hu) x hx
          obtain ⟨g, hgE, hxg, hgsub⟩ := chain hT G r t hdt hadj hconn S' hS'E hmS p s(u, v) heE
            (Sym2.mem_mk_left u v) hbase
          obtain ⟨i, hfi, hgi⟩ := hadj c0.1 hfE g hgE
            ⟨x, by rw [hxy]; exact Sym2.mem_mk_left x y, hxg⟩
          exact Finset.mem_erase.2 ⟨hne, fin_mem hT r t hdt (hconn _ hfE) hmf hfi (hgsub i hgi)⟩
        have h1 := Finset.card_le_card hsubset
        rw [Finset.card_map, Finset.card_erase_of_mem het] at h1
        have := hwidth t
        omega
      refine ⟨steps ++ [(A, Bv)], VS_append hvs hA hBv hAB hu hv huv, ?_, hP' ▸ hpart',
        hP' ▸ hI1', hP' ▸ hI2'⟩
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hcut s hs
      · rw [List.mem_singleton] at hs; subst hs; exact hnew

end Build

end AgnosticTNS.Aux.MSpf

open AgnosticTNS.Aux.MSpf in
theorem solution {n : ℕ} {ι : Type} [Fintype ι] (G : SimpleGraph (Fin n))
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Sym2 (Fin n))) (k : ℕ)
    (hsub : ∀ i, B i ⊆ G.edgeFinset)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i)
    (hadj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i)
    (hconn : ∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ k + 1) :
    ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps ≤ k := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨S, hSE, hcard, -, steps, hvs, hcut, hpart, -, hI2⟩ :=
    build G T hT B k hcov hadj hconn hwidth r _ le_rfl
  have hSeq : S = G.edgeFinset := Finset.eq_of_subset_of_card_le hSE (by rw [hcard])
  refine ⟨steps, ⟨hvs, ?_⟩, ?_⟩
  · intro X hX u hu v huv
    obtain ⟨p⟩ := huv
    have step : ∀ a a', G.Adj a a' → a ∈ X → a' ∈ X := by
      intro a a' haa ha
      have hmem : s(a, a') ∈ S := by rw [hSeq]; simpa using haa
      obtain ⟨Y, hY, hz⟩ := hI2 _ hmem
      have := eq_of_mem_inter hpart hY hX ⟨a, Finset.mem_inter.2 ⟨hz a (Sym2.mem_mk_left a a'), ha⟩⟩
      exact this ▸ hz a' (Sym2.mem_mk_right a a')
    induction p with
    | nil => exact hu
    | cons h q ih => exact ih (step _ _ h hu)
  · unfold contrComplexity
    apply foldr_le
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact hcut s hs
