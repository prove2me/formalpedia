-- Prove2me | solution 1 for MildHamilton.Main.comparator_of_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:58.393182+00:00
-- url     : https://prove2.me/submissions/64c4f4f9-2a9a-4a85-bba6-d74d0c83ac27

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MildHamilton.Main



namespace MHx_CMP

section gen
variable {V : Type*} [DecidableEq V] {k : ℕ}

def seg (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V) (x y : Fin k) : List V :=
  if (x, y) ∈ P then MildHamilton.Main.interior (Q (x, y))
  else if (y, x) ∈ P then (MildHamilton.Main.interior (Q (y, x))).reverse else []

def expand (c : Fin k → V) (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V) :
    List (Fin k) → List V
  | [] => []
  | [x] => [c x]
  | x :: y :: t => c x :: (seg P Q x y ++ expand c P Q (y :: t))

theorem rpath_decomp {r : V → V → Prop} {u v : V} {l : List V} (h : IsRPath r u v l)
    (huv : u ≠ v) : l = u :: (MildHamilton.Main.interior l ++ [v]) := by
  obtain ⟨_, _, hh, hl⟩ := h
  match l, hh with
  | u' :: t, hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have ht : t ≠ [] := by
      rintro rfl
      simp at hl
      exact huv hl
    have hl' : t.getLast? = some v := by
      cases t with
      | nil => exact absurd rfl ht
      | cons a t' => rw [List.getLast?_cons_cons] at hl; exact hl
    simp only [MildHamilton.Main.interior, List.tail_cons, List.cons.injEq, true_and]
    exact (List.dropLast_append_getLast? v (by simp [hl'])).symm

theorem interior_nodup {l : List V} (h : l.Nodup) : (MildHamilton.Main.interior l).Nodup :=
  h.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _))

theorem mem_seg {P : Finset (Fin k × Fin k)} {Q : Fin k × Fin k → List V} {x y : Fin k} {v : V}
    (h : v ∈ seg P Q x y) : ∃ e ∈ P, v ∈ MildHamilton.Main.interior (Q e) ∧ (e = (x, y) ∨ e = (y, x)) := by
  unfold seg at h
  split_ifs at h with h1 h2
  · exact ⟨_, h1, h, Or.inl rfl⟩
  · exact ⟨_, h2, List.mem_reverse.mp h, Or.inr rfl⟩
  · simp at h

theorem expand_cons (c : Fin k → V) (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V)
    (y : Fin k) (t : List (Fin k)) : ∃ rest, expand c P Q (y :: t) = c y :: rest := by
  cases t with
  | nil => exact ⟨[], rfl⟩
  | cons z t => exact ⟨_, rfl⟩

theorem mem_expand {c : Fin k → V} {P : Finset (Fin k × Fin k)} {Q : Fin k × Fin k → List V} :
    ∀ {L : List (Fin k)} {v : V}, v ∈ expand c P Q L →
      (∃ z ∈ L, v = c z) ∨ ∃ e ∈ P, v ∈ MildHamilton.Main.interior (Q e) ∧ e.1 ∈ L ∧ e.2 ∈ L
  | [], v, h => by simp [expand] at h
  | [x], v, h => by
    simp only [expand, List.mem_singleton] at h
    exact Or.inl ⟨x, by simp, h⟩
  | x :: y :: t, v, h => by
    simp only [expand, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact Or.inl ⟨x, by simp, h⟩
    · obtain ⟨e, he, hv, hxy⟩ := mem_seg h
      refine Or.inr ⟨e, he, hv, ?_⟩
      rcases hxy with rfl | rfl <;> simp
    · rcases mem_expand h with ⟨z, hz, rfl⟩ | ⟨e, he, hv, h1, h2⟩
      · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
      · exact Or.inr ⟨e, he, hv, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem expand_head (c : Fin k → V) (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V) :
    ∀ L : List (Fin k), (expand c P Q L).head? = L.head?.map c
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem expand_last (c : Fin k → V) (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V) :
    ∀ L : List (Fin k), (expand c P Q L).getLast? = L.getLast?.map c
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    have ih := expand_last c P Q (y :: t)
    obtain ⟨rest, hr⟩ := expand_cons c P Q y t
    show (c x :: (seg P Q x y ++ expand c P Q (y :: t))).getLast? = _
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by rw [hr]; simp), ih,
      List.getLast?_cons_cons]

variable {r : V → V → Prop}

theorem expand_chain (hsymm : ∀ x y, r x y → r y x) (c : Fin k → V) (hinj : Function.Injective c)
    (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V)
    (hP1 : ∀ e ∈ P, e.1 ≠ e.2) (hQ : ∀ e ∈ P, IsRPath r (c e.1) (c e.2) (Q e)) :
    ∀ {L : List (Fin k)}, L.IsChain (fun x y => (x, y) ∈ P ∨ (y, x) ∈ P ∨ r (c x) (c y)) →
      (expand c P Q L).IsChain r
  | [], _ => by simp [expand]
  | [_], _ => by simp [expand]
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons] at h
    have ih := expand_chain hsymm c hinj P Q hP1 hQ h.2
    obtain ⟨rest, hr⟩ := expand_cons c P Q y t
    have hstep : (c x :: (seg P Q x y ++ [c y])).IsChain r := by
      unfold seg
      split_ifs with h1 h2
      · have := rpath_decomp (hQ _ h1) (fun h => hP1 _ h1 (hinj h))
        rw [← this]; exact (hQ _ h1).1
      · have hd := rpath_decomp (hQ _ h2) (fun h => hP1 _ h2 (hinj h))
        have hc := (hQ _ h2).1
        rw [hd] at hc
        have := List.isChain_reverse.mpr (hc.imp (fun a b hab => hsymm a b hab))
        simpa using this
      · rcases h.1 with h' | h' | h'
        · exact absurd h' h1
        · exact absurd h' h2
        · simpa using h'
    show (c x :: (seg P Q x y ++ expand c P Q (y :: t))).IsChain r
    rw [hr]
    have := List.IsChain.append_overlap (l₁ := c x :: seg P Q x y) (l₂ := [c y]) (l₃ := rest)
      (by simpa using hstep) (by rw [hr] at ih; simpa using ih) (by simp)
    simpa using this

theorem expand_nodup (c : Fin k → V) (hinj : Function.Injective c)
    (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V)
    (hQn : ∀ e ∈ P, (Q e).Nodup)
    (hR : ∀ e ∈ P, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∉ Set.range c)
    (hD : ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → List.Disjoint (MildHamilton.Main.interior (Q e)) (MildHamilton.Main.interior (Q e'))) :
    ∀ {L : List (Fin k)}, L.Nodup → (expand c P Q L).Nodup
  | [], _ => by simp [expand]
  | [_], _ => by simp [expand]
  | x :: y :: t, h => by
    have ih := expand_nodup c hinj P Q hQn hR hD (List.nodup_cons.mp h).2
    have hx : x ∉ y :: t := (List.nodup_cons.mp h).1
    show (c x :: (seg P Q x y ++ expand c P Q (y :: t))).Nodup
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, ih, ?_⟩
    · rw [List.mem_append, not_or]
      constructor
      · intro hm
        obtain ⟨e, he, hv, _⟩ := mem_seg hm
        exact hR e he _ hv ⟨x, rfl⟩
      · intro hm
        rcases mem_expand hm with ⟨z, hz, hzx⟩ | ⟨e, he, hv, _⟩
        · exact hx (hinj hzx ▸ hz)
        · exact hR e he _ hv ⟨x, rfl⟩
    · unfold seg
      split_ifs with h1 h2
      · exact interior_nodup (hQn _ h1)
      · exact List.nodup_reverse.mpr (interior_nodup (hQn _ h2))
      · exact List.nodup_nil
    · intro a ha b hb hab
      subst hab
      obtain ⟨e, he, hv, hexy⟩ := mem_seg ha
      rcases mem_expand hb with ⟨z, _, rfl⟩ | ⟨e', he', hv', h1, h2⟩
      · exact hR e he _ hv ⟨z, rfl⟩
      · by_cases hee : e = e'
        · subst hee
          rcases hexy with rfl | rfl
          · exact hx h1
          · exact hx h2
        · exact hD e he e' he' hee hv hv'

/-- adjacency of `x, y` in `L` -/
def Adj (L : List (Fin k)) (x y : Fin k) : Prop :=
  ∃ i, ∃ h : i + 1 < L.length, L[i] = x ∧ L[i + 1] = y

theorem seg_sub (P : Finset (Fin k × Fin k)) (Q : Fin k × Fin k → List V)
    (hanti : ∀ e ∈ P, (e.2, e.1) ∉ P) (e : Fin k × Fin k) (he : e ∈ P) {v : V}
    (hv : v ∈ MildHamilton.Main.interior (Q e)) : v ∈ seg P Q e.1 e.2 ∧ v ∈ seg P Q e.2 e.1 := by
  constructor
  · unfold seg; rw [if_pos he]; exact hv
  · unfold seg; rw [if_neg (hanti e he), if_pos he]; exact List.mem_reverse.mpr hv

theorem mem_expand_of_adj (c : Fin k → V) (P : Finset (Fin k × Fin k))
    (Q : Fin k × Fin k → List V) {x y : Fin k} {v : V} (hv : v ∈ seg P Q x y) :
    ∀ {L : List (Fin k)}, Adj L x y → v ∈ expand c P Q L
  | [], ⟨i, hi, _⟩ => by simp at hi
  | [_], ⟨i, hi, _⟩ => by simp at hi
  | a :: b :: t, ⟨i, hi, h1, h2⟩ => by
    show v ∈ c a :: (seg P Q a b ++ expand c P Q (b :: t))
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      subst h1; subst h2
      simp [hv]
    | succ i =>
      have : Adj (b :: t) x y := ⟨i, by simp at hi ⊢; omega, by simpa using h1, by simpa using h2⟩
      have := mem_expand_of_adj c P Q hv this
      simp [this]


theorem mem_expand_of_mem (c : Fin k → V) (P : Finset (Fin k × Fin k))
    (Q : Fin k × Fin k → List V) : ∀ {L : List (Fin k)} {z : Fin k}, z ∈ L → c z ∈ expand c P Q L
  | [], _, h => by simp at h
  | [_], _, h => by simp at h; simp [expand, h]
  | a :: b :: t, z, h => by
    show c z ∈ c a :: (seg P Q a b ++ expand c P Q (b :: t))
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := mem_expand_of_mem c P Q h
      simp [this]

def Step (P : Finset (Fin k × Fin k)) (x y : Fin k) : Prop :=
  (x, y) ∈ P ∨ (y, x) ∈ P ∨ y = finRotate k x ∨ x = finRotate k y

structure PathSys (P : Finset (Fin k × Fin k)) (L1 L2 : List (Fin k)) (u1 v1 u2 v2 : Fin k) :
    Prop where
  h1 : L1.head? = some u1
  l1 : L1.getLast? = some v1
  h2 : L2.head? = some u2
  l2 : L2.getLast? = some v2
  n1 : L1.Nodup
  n2 : L2.Nodup
  cov : ∀ z, z ∈ L1 ∨ z ∈ L2
  dis : ∀ z, z ∈ L1 → z ∉ L2
  c1 : L1.IsChain (Step P)
  c2 : L2.IsChain (Step P)
  pe : ∀ e ∈ P, Adj L1 e.1 e.2 ∨ Adj L1 e.2 e.1 ∨ Adj L2 e.1 e.2 ∨ Adj L2 e.2 e.1

theorem realize {P : Finset (Fin k × Fin k)} {L1 L2 : List (Fin k)} {u1 v1 u2 v2 : Fin k}
    (hS : PathSys P L1 L2 u1 v1 u2 v2) (hP1 : ∀ e ∈ P, e.1 ≠ e.2)
    (hanti : ∀ e ∈ P, (e.2, e.1) ∉ P)
    (hsymm : ∀ x y, r x y → r y x) (c : Fin k → V) (hinj : Function.Injective c)
    (hcyc : ∀ i : Fin k, r (c i) (c (finRotate k i))) (Q : Fin k × Fin k → List V)
    (hQ : ∀ e ∈ P, IsRPath r (c e.1) (c e.2) (Q e))
    (hR : ∀ e ∈ P, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∉ Set.range c)
    (hD : ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' →
      List.Disjoint (MildHamilton.Main.interior (Q e)) (MildHamilton.Main.interior (Q e'))) :
    IsRPath r (c u1) (c v1) (expand c P Q L1) ∧ IsRPath r (c u2) (c v2) (expand c P Q L2) ∧
      List.Disjoint (expand c P Q L1) (expand c P Q L2) ∧
      ∀ v, v ∈ (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset) ↔
        v ∈ expand c P Q L1 ∨ v ∈ expand c P Q L2 := by
  have hst : ∀ x y, Step P x y → (x, y) ∈ P ∨ (y, x) ∈ P ∨ r (c x) (c y) := by
    intro x y h
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst h; exact Or.inr (Or.inr (hcyc x))
    · subst h; exact Or.inr (Or.inr (hsymm _ _ (hcyc y)))
  have hQn : ∀ e ∈ P, (Q e).Nodup := fun e he => (hQ e he).2.1
  have path : ∀ {L : List (Fin k)} {u v : Fin k}, L.head? = some u → L.getLast? = some v →
      L.Nodup → L.IsChain (Step P) → IsRPath r (c u) (c v) (expand c P Q L) := by
    intro L u v hh hl hn hc
    refine ⟨expand_chain hsymm c hinj P Q hP1 hQ (hc.imp (fun x y h => hst x y h)),
      expand_nodup c hinj P Q hQn hR hD hn, ?_, ?_⟩
    · rw [expand_head, hh]; rfl
    · rw [expand_last, hl]; rfl
  refine ⟨path hS.h1 hS.l1 hS.n1 hS.c1, path hS.h2 hS.l2 hS.n2 hS.c2, ?_, ?_⟩
  · intro v h1 h2
    rcases mem_expand h1 with ⟨z, hz, rfl⟩ | ⟨e, he, hv, he1, _⟩
    · rcases mem_expand h2 with ⟨z', hz', hzz⟩ | ⟨e', he', hv', _, _⟩
      · exact hS.dis z hz (hinj hzz ▸ hz')
      · exact hR e' he' _ hv' ⟨z, rfl⟩
    · rcases mem_expand h2 with ⟨z', _, rfl⟩ | ⟨e', he', hv', he1', _⟩
      · exact hR e he _ hv ⟨z', rfl⟩
      · by_cases hee : e = e'
        · subst hee; exact hS.dis _ he1 he1'
        · exact hD e he e' he' hee hv hv'
  · intro v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
        rcases hS.cov z with hz | hz
        · exact Or.inl (mem_expand_of_mem c P Q hz)
        · exact Or.inr (mem_expand_of_mem c P Q hz)
      · obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
        rw [List.mem_toFinset] at hv
        have hd := rpath_decomp (hQ e he) (fun h => hP1 e he (hinj h))
        rw [hd] at hv
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | hv | rfl
        · rcases hS.cov e.1 with hz | hz
          · exact Or.inl (mem_expand_of_mem c P Q hz)
          · exact Or.inr (mem_expand_of_mem c P Q hz)
        · obtain ⟨hs1, hs2⟩ := seg_sub P Q hanti e he hv
          rcases hS.pe e he with h | h | h | h
          · exact Or.inl (mem_expand_of_adj c P Q hs1 h)
          · exact Or.inl (mem_expand_of_adj c P Q hs2 h)
          · exact Or.inr (mem_expand_of_adj c P Q hs1 h)
          · exact Or.inr (mem_expand_of_adj c P Q hs2 h)
        · rcases hS.cov e.2 with hz | hz
          · exact Or.inl (mem_expand_of_mem c P Q hz)
          · exact Or.inr (mem_expand_of_mem c P Q hz)
    · intro hv
      have key : ∀ {L : List (Fin k)}, v ∈ expand c P Q L →
          v ∈ (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset) := by
        intro L h
        rcases mem_expand h with ⟨z, _, rfl⟩ | ⟨e, he, hv, _, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩)
          rw [List.mem_toFinset]
          exact ((List.dropLast_sublist _).trans (List.tail_sublist _)).subset hv
      rcases hv with hv | hv
      · exact key hv
      · exact key hv

theorem comparator_of_sys {P : Finset (Fin k × Fin k)} {a1 a2 b1 b2 : Fin k}
    (h12 : a1 ≠ a2) (h11 : a1 ≠ b1) (h1b2 : a1 ≠ b2) (h21 : a2 ≠ b1) (h22 : a2 ≠ b2)
    (hb : b1 ≠ b2) (hP1 : ∀ e ∈ P, e.1 ≠ e.2) (hanti : ∀ e ∈ P, (e.2, e.1) ∉ P)
    {S1 S2 X1 X2 : List (Fin k)} (hS : PathSys P S1 S2 a1 b1 a2 b2)
    (hX : PathSys P X1 X2 a1 b2 a2 b1)
    (hsymm : ∀ x y, r x y → r y x) (c : Fin k → V) (hinj : Function.Injective c)
    (hcyc : ∀ i : Fin k, r (c i) (c (finRotate k i))) (Q : Fin k × Fin k → List V)
    (hQ : ∀ e ∈ P, IsRPath r (c e.1) (c e.2) (Q e))
    (hR : ∀ e ∈ P, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∉ Set.range c)
    (hD : ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' →
      List.Disjoint (MildHamilton.Main.interior (Q e)) (MildHamilton.Main.interior (Q e'))) :
    IsComparator r (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset)
      {c a1, c a2} {c b1, c b2} := by
  obtain ⟨hS1, hS2, hSd, hSc⟩ := realize hS hP1 hanti hsymm c hinj hcyc Q hQ hR hD
  obtain ⟨hX1, hX2, hXd, hXc⟩ := realize hX hP1 hanti hsymm c hinj hcyc Q hQ hR hD
  have ca : c a1 ≠ c a2 := hinj.ne h12
  have cb : c b1 ≠ c b2 := hinj.ne hb
  have W1 : ∀ z, c z ∈ (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset) :=
    fun z => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Finset.card_pair ca⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact W1 _
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact W1 _
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact h11 (hinj h)
    · exact h1b2 (hinj h)
    · exact h21 (hinj h)
    · exact h22 (hinj h)
  · rw [Finset.card_pair ca, Finset.card_pair cb]
  · intro ϕ
    have hA : ∀ a : ({c a1, c a2} : Finset V), (a : V) = c a1 ∨ (a : V) = c a2 := fun a => by
      rcases Finset.mem_insert.mp a.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    have hB : ∀ b : ({c b1, c b2} : Finset V), (b : V) = c b1 ∨ (b : V) = c b2 := fun b => by
      rcases Finset.mem_insert.mp b.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    let bb1 : ({c b1, c b2} : Finset V) := ⟨c b1, by simp⟩
    let bb2 : ({c b1, c b2} : Finset V) := ⟨c b2, by simp⟩
    let aa1 : ({c a1, c a2} : Finset V) := ⟨c a1, by simp⟩
    let aa2 : ({c a1, c a2} : Finset V) := ⟨c a2, by simp⟩
    have hAA : ∀ a : ({c a1, c a2} : Finset V), a = aa1 ∨ a = aa2 := fun a => by
      rcases hA a with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hBB : ∀ b : ({c b1, c b2} : Finset V), b = bb1 ∨ b = bb2 := fun b => by
      rcases hB b with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hbb : bb1 ≠ bb2 := fun h => cb (congrArg Subtype.val h)
    have haa : aa1 ≠ aa2 := fun h => ca (congrArg Subtype.val h)
    set σ : ({c a1, c a2} : Finset V) ≃ ({c b1, c b2} : Finset V) := ϕ.trans (Equiv.swap bb1 bb2) with hσ
    let path : ({c a1, c a2} : Finset V) → List V := fun a =>
      if (a : V) = c a1 then (if ((σ a : ({c b1, c b2} : Finset V)) : V) = c b1 then expand c P Q S1 else expand c P Q X1)
      else (if ((σ a : ({c b1, c b2} : Finset V)) : V) = c b1 then expand c P Q X2 else expand c P Q S2)
    have hσ12 : (σ aa1 = bb1 ∧ σ aa2 = bb2) ∨ (σ aa1 = bb2 ∧ σ aa2 = bb1) := by
      have hne : σ aa1 ≠ σ aa2 := fun h => haa (σ.injective h)
      rcases hBB (σ aa1) with h1 | h1 <;> rcases hBB (σ aa2) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hne
    have hpa : (path aa1 = expand c P Q S1 ∧ path aa2 = expand c P Q S2) ∨
        (path aa1 = expand c P Q X1 ∧ path aa2 = expand c P Q X2) := by
      rcases hσ12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        constructor
        · simp only [path, h1, bb1, aa1, if_true]
        · simp only [path, h2, bb2, aa2, if_neg ca.symm, if_neg cb.symm]
      · right
        constructor
        · simp only [path, h1, bb2, aa1, if_true, if_neg cb.symm]
        · simp only [path, h2, bb1, aa2, if_neg ca.symm, if_true]
    refine ⟨σ, path, ?_, ?_, ?_, ?_⟩
    · intro a
      rcases hA a with ha | ha <;> rcases hB (σ a) with hb | hb
      · have hp : path a = expand c P Q S1 := by simp [path, ha, hb]
        rw [hp, ha, hb]; exact hS1
      · have hp : path a = expand c P Q X1 := by simp [path, ha, hb, cb.symm]
        rw [hp, ha, hb]; exact hX1
      · have hp : path a = expand c P Q X2 := by simp [path, ha, hb, ca.symm]
        rw [hp, ha, hb]; exact hX2
      · have hp : path a = expand c P Q S2 := by simp [path, ha, hb, ca.symm, cb.symm]
        rw [hp, ha, hb]; exact hS2
    · intro v
      rw [show (∃ a : ({c a1, c a2} : Finset V), v ∈ path a) ↔ v ∈ path aa1 ∨ v ∈ path aa2 from
        ⟨fun ⟨a, ha⟩ => (hAA a).elim (fun h => Or.inl (h ▸ ha)) (fun h => Or.inr (h ▸ ha)),
          fun h => h.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)⟩]
      rcases hpa with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · rw [p1, p2]; exact hSc v
      · rw [p1, p2]; exact hXc v
    · intro a a' hne
      rcases hAA a with rfl | rfl <;> rcases hAA a' with rfl | rfl
      · exact absurd rfl hne
      · rcases hpa with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rw [p1, p2]
        · exact hSd
        · exact hXd
      · rcases hpa with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rw [p1, p2]
        · exact hSd.symm
        · exact hXd.symm
      · exact absurd rfl hne
    · have hfix : ∀ x : ({c a1, c a2} : Finset V), (σ.trans ϕ.symm) x ≠ x := by
        intro x hx
        have h1 : ϕ ((σ.trans ϕ.symm) x) = ϕ x := by rw [hx]
        rw [Equiv.trans_apply, Equiv.apply_symm_apply, hσ, Equiv.trans_apply] at h1
        have h2 : Equiv.swap bb1 bb2 (ϕ x) = ϕ x := h1
        exact (Equiv.swap_apply_ne_self_iff.mpr ⟨hbb, hBB (ϕ x)⟩) h2
      refine ⟨Set.bijOn_univ.mpr (Equiv.bijective _), ?_⟩
      intro x _ y _
      by_cases hxy : x = y
      · subst hxy; exact Equiv.Perm.SameCycle.refl _ _
      · refine ⟨1, ?_⟩
        rw [zpow_one]
        rcases hAA x with hx | hx <;> rcases hAA y with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · rw [hx, hy]
          rcases hAA ((σ.trans ϕ.symm) aa1) with h | h
          · exact (hfix aa1 h).elim
          · exact h
        · rw [hx, hy]
          rcases hAA ((σ.trans ϕ.symm) aa2) with h | h
          · exact h
          · exact (hfix aa2 h).elim
        · exact (hxy (hx.trans hy.symm)).elim

end gen

end MHx_CMP


namespace MHx_CMP

section fam

def toF (k : ℕ) [NeZero k] (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ (NeZero.pos k)⟩

theorem toF_val {k : ℕ} [NeZero k] {n : ℕ} (h : n < k) : (toF k n).val = n := by
  simp [toF, Nat.mod_eq_of_lt h]

theorem toF_inj {k : ℕ} [NeZero k] {x y : ℕ} (hx : x < k) (hy : y < k) :
    toF k x = toF k y ↔ x = y := by
  rw [Fin.ext_iff, toF_val hx, toF_val hy]

theorem finRotate_val {k : ℕ} [NeZero k] (x : Fin k) : (finRotate k x).val = (x.val + 1) % k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
  rw [finRotate_succ_apply, Fin.val_add]
  rcases m with _ | m
  · simp
  · simp [Fin.val_one]

/-- the list `h 0, …, h (n-1)` in `Fin k` -/
def mlist (k : ℕ) [NeZero k] (n : ℕ) (h : ℕ → ℕ) : List (Fin k) :=
  (List.range n).map (fun i => toF k (h i))

theorem mlist_length {k : ℕ} [NeZero k] (n : ℕ) (h : ℕ → ℕ) : (mlist k n h).length = n := by
  simp [mlist]

theorem mlist_get {k : ℕ} [NeZero k] (n : ℕ) (h : ℕ → ℕ) (i : ℕ) (hi : i < (mlist k n h).length) :
    (mlist k n h)[i] = toF k (h i) := by
  simp [mlist]

theorem mlist_head {k : ℕ} [NeZero k] {n : ℕ} (h : ℕ → ℕ) (hn : 1 ≤ n) :
    (mlist k n h).head? = some (toF k (h 0)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [mlist, List.range_succ_eq_map]

theorem mlist_last {k : ℕ} [NeZero k] {n : ℕ} (h : ℕ → ℕ) (hn : 1 ≤ n) :
    (mlist k n h).getLast? = some (toF k (h (n - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [mlist, List.range_succ]

theorem mem_mlist {k : ℕ} [NeZero k] {n : ℕ} {h : ℕ → ℕ} {z : Fin k} :
    z ∈ mlist k n h ↔ ∃ i < n, toF k (h i) = z := by
  simp [mlist]

theorem mlist_nodup {k : ℕ} [NeZero k] {n : ℕ} {h : ℕ → ℕ} (hb : ∀ i < n, h i < k)
    (hi : ∀ i < n, ∀ j < n, h i = h j → i = j) : (mlist k n h).Nodup := by
  unfold mlist
  refine List.Nodup.map_on ?_ List.nodup_range
  intro x hx y hy hxy
  rw [List.mem_range] at hx hy
  exact hi x hx y hy ((toF_inj (hb x hx) (hb y hy)).mp hxy)

theorem mlist_chain {k : ℕ} [NeZero k] {n : ℕ} {h : ℕ → ℕ} (R : Fin k → Fin k → Prop)
    (hs : ∀ i, i + 1 < n → R (toF k (h i)) (toF k (h (i + 1)))) : (mlist k n h).IsChain R := by
  unfold mlist
  rw [List.isChain_map, List.isChain_range]
  intro m hm
  exact hs m (by omega)


theorem mlist_adj {k : ℕ} [NeZero k] {n : ℕ} {h : ℕ → ℕ} {x y : ℕ} (i : ℕ) (hi : i + 1 < n)
    (hx : h i = x) (hy : h (i + 1) = y) :
    ∃ j, ∃ hj : j + 1 < (mlist k n h).length,
      (mlist k n h)[j] = toF k x ∧ (mlist k n h)[j + 1] = toF k y :=
  ⟨i, by rw [mlist_length]; exact hi, by rw [mlist_get, hx], by rw [mlist_get, hy]⟩

/-! The family for `k ≥ 6`. -/

def f0 (k i : ℕ) : ℕ :=
  if i + 4 < k then (if i % 2 = 0 then i + 3 else i + 1) else if i + 4 = k then k - 2 else k - 1

def gX (k i : ℕ) : ℕ :=
  if i < 2 * ((k - 2) / 4) then (if i % 2 = 0 then 2 * i + 3 else 2 * i + 2)
  else if (i - 2 * ((k - 2) / 4)) % 2 = 0 then 4 * (k / 4) - 2 - 2 * (i - 2 * ((k - 2) / 4))
  else 4 * (k / 4) - 1 - 2 * (i - 2 * ((k - 2) / 4))

def pa (k j : ℕ) : ℕ := if j + 3 < k / 2 then 2 * j + 2 else k - 4
def pb (k j : ℕ) : ℕ := if j + 3 < k / 2 then 2 * j + 5 else k - 2

def isP (k x y : ℕ) : Prop :=
  (x % 2 = 0 ∧ 2 ≤ x ∧ x + 6 ≤ k ∧ y = x + 3) ∨ (x + 4 = k ∧ y + 2 = k)

def StepN (k x y : ℕ) : Prop :=
  isP k x y ∨ isP k y x ∨ y = x + 1 ∨ x = y + 1 ∨ (x + 1 = k ∧ y = 0) ∨ (y + 1 = k ∧ x = 0)

def famP (k : ℕ) [NeZero k] : Finset (Fin k × Fin k) :=
  (Finset.range (k / 2 - 2)).image (fun j => (toF k (pa k j), toF k (pb k j)))

theorem mem_famP {k : ℕ} [NeZero k] {e : Fin k × Fin k} :
    e ∈ famP k ↔ ∃ j < k / 2 - 2, (toF k (pa k j), toF k (pb k j)) = e := by
  simp [famP]

theorem isP_mem {k : ℕ} [NeZero k] (hk : k % 2 = 0) (h6 : 6 ≤ k) {x y : ℕ} (h : isP k x y) :
    (toF k x, toF k y) ∈ famP k := by
  rw [mem_famP]
  unfold isP at h
  by_cases hx : x + 4 = k
  · refine ⟨k / 2 - 3, by omega, ?_⟩
    have h1 : pa k (k / 2 - 3) = x := by unfold pa; split_ifs <;> omega
    have h2 : pb k (k / 2 - 3) = y := by unfold pb; split_ifs <;> omega
    rw [h1, h2]
  · refine ⟨(x - 2) / 2, by omega, ?_⟩
    have h1 : pa k ((x - 2) / 2) = x := by unfold pa; split_ifs <;> omega
    have h2 : pb k ((x - 2) / 2) = y := by unfold pb; split_ifs <;> omega
    rw [h1, h2]

theorem stepN_step {k : ℕ} [NeZero k] (hk : k % 2 = 0) (h6 : 6 ≤ k) {x y : ℕ} (hx : x < k)
    (hy : y < k) (h : StepN k x y) :
    Step (famP k) (toF k x) (toF k y) := by
  unfold StepN at h
  unfold Step
  rcases h with h | h | h | h | h | h
  · exact Or.inl (isP_mem hk h6 h)
  · exact Or.inr (Or.inl (isP_mem hk h6 h))
  · right; right; left
    rw [Fin.ext_iff, finRotate_val, toF_val hx, toF_val hy, Nat.mod_eq_of_lt (by omega)]
    exact h
  · right; right; right
    rw [Fin.ext_iff, finRotate_val, toF_val hx, toF_val hy, Nat.mod_eq_of_lt (by omega)]
    exact h
  · right; right; left
    rw [Fin.ext_iff, finRotate_val, toF_val hx, toF_val hy, h.1, Nat.mod_self]
    exact h.2
  · right; right; right
    rw [Fin.ext_iff, finRotate_val, toF_val hx, toF_val hy, h.1, Nat.mod_self]
    exact h.2

theorem fin_eq_toF {k : ℕ} [NeZero k] {z : Fin k} {n : ℕ} (h : z.val = n) : toF k n = z := by
  apply Fin.ext; rw [toF_val (h ▸ z.2), h]

theorem mem_pair_toF {k : ℕ} [NeZero k] {z : Fin k} {a b : ℕ} (ha : a < k) (hb : b < k) :
    z ∈ [toF k a, toF k b] ↔ z.val = a ∨ z.val = b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, toF_val ha, toF_val hb]

theorem f0_lt {k : ℕ} (h6 : 6 ≤ k) {i : ℕ} : f0 k i < k := by unfold f0; split_ifs <;> omega

theorem gX_lt {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) {i : ℕ} (hi : i < k - 2) : gX k i < k := by
  unfold gX; split_ifs <;> omega

theorem pa_lt {k : ℕ} (h6 : 6 ≤ k) {j : ℕ} : pa k j < k := by unfold pa; split_ifs <;> omega
theorem pb_lt {k : ℕ} (h6 : 6 ≤ k) {j : ℕ} : pb k j < k := by unfold pb; split_ifs <;> omega

theorem pair_chain {k : ℕ} [NeZero k] (hk : k % 2 = 0) (h6 : 6 ≤ k) {a b : ℕ} (ha : a < k)
    (hb : b < k) (h : StepN k a b) : [toF k a, toF k b].IsChain (Step (famP k)) := by
  simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
  exact stepN_step hk h6 ha hb h

theorem pair_nodup {k : ℕ} [NeZero k] {a b : ℕ} (ha : a < k) (hb : b < k) (h : a ≠ b) :
    [toF k a, toF k b].Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, List.nodup_singleton _⟩
  simp only [List.mem_singleton, toF_inj ha hb]
  exact h

theorem f0_ge {k : ℕ} (h6 : 6 ≤ k) (i : ℕ) : 2 ≤ f0 k i := by unfold f0; split_ifs <;> omega

theorem gX_range {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) {i : ℕ} (hi : i < k - 2) :
    1 ≤ gX k i ∧ gX k i + 2 ≤ k := by
  unfold gX; split_ifs <;> omega

theorem f0_inj {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) :
    ∀ i < k - 2, ∀ j < k - 2, f0 k i = f0 k j → i = j := by
  intro i hi j hj h; unfold f0 at h; split_ifs at h <;> omega

theorem gX_inj {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) :
    ∀ i < k - 2, ∀ j < k - 2, gX k i = gX k j → i = j := by
  intro i hi j hj h; unfold gX at h; split_ifs at h <;> omega

theorem f0_step {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (i : ℕ) (hi : i + 1 < k - 2) :
    StepN k (f0 k i) (f0 k (i + 1)) := by
  unfold StepN isP f0; split_ifs <;> omega

theorem gX_cases (k i : ℕ) :
    (i < 2 * ((k - 2) / 4) ∧ i % 2 = 0 ∧ gX k i = 2 * i + 3) ∨
    (i < 2 * ((k - 2) / 4) ∧ i % 2 = 1 ∧ gX k i = 2 * i + 2) ∨
    (2 * ((k - 2) / 4) ≤ i ∧ (i - 2 * ((k - 2) / 4)) % 2 = 0 ∧
      gX k i = 4 * (k / 4) - 2 - 2 * (i - 2 * ((k - 2) / 4))) ∨
    (2 * ((k - 2) / 4) ≤ i ∧ (i - 2 * ((k - 2) / 4)) % 2 = 1 ∧
      gX k i = 4 * (k / 4) - 1 - 2 * (i - 2 * ((k - 2) / 4))) := by
  unfold gX; split_ifs <;> omega

theorem gX_step {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (i : ℕ) (hi : i + 1 < k - 2) :
    StepN k (gX k i) (gX k (i + 1)) := by
  have hUD : (k = 4 * ((k - 2) / 4) + 2 ∧ k / 4 = (k - 2) / 4) ∨
      (k = 4 * ((k - 2) / 4) + 4 ∧ k / 4 = (k - 2) / 4 + 1) := by omega
  have e1 := gX_cases k i
  have e2 := gX_cases k (i + 1)
  generalize gX k i = x at *
  generalize gX k (i + 1) = y at *
  generalize (k - 2) / 4 = U at *
  generalize k / 4 = D at *
  unfold StepN isP
  rcases hUD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases e1 with ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ <;>
  rcases e2 with ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩
  all_goals first
    | (exfalso; omega)
    | exact Or.inr (Or.inr (Or.inl (by omega)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    | exact Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    | exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    | exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    | exact Or.inr (Or.inl (Or.inr ⟨by omega, by omega⟩))

theorem f0_cov {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (n : ℕ) (hn : n < k) (h2 : 2 ≤ n) :
    ∃ i < k - 2, f0 k i = n := by
  refine ⟨if n + 2 = k then k - 4 else if n + 1 = k then k - 3
    else if n % 2 = 1 then n - 3 else n - 1, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold f0; split_ifs <;> omega

theorem gX_cov {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (n : ℕ) (h1 : 1 ≤ n) (h2 : n + 2 ≤ k) :
    ∃ i < k - 2, gX k i = n := by
  refine ⟨if n % 4 = 3 then (n - 3) / 2 else if n % 4 = 0 then (n - 2) / 2
    else if n % 2 = 0 then 2 * ((k - 2) / 4) + (4 * (k / 4) - 2 - n) / 2
    else 2 * ((k - 2) / 4) + (4 * (k / 4) - 1 - n) / 2, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold gX; split_ifs <;> omega

theorem f0_pe {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (j : ℕ) (hj : j < k / 2 - 2) :
    ∃ i, i + 1 < k - 2 ∧ f0 k i = pa k j ∧ f0 k (i + 1) = pb k j := by
  by_cases h : j + 3 < k / 2
  · refine ⟨2 * j + 1, by omega, ?_, ?_⟩
    · unfold f0 pa; split_ifs <;> omega
    · unfold f0 pb; split_ifs <;> omega
  · refine ⟨k - 5, by omega, ?_, ?_⟩
    · unfold f0 pa; split_ifs <;> omega
    · unfold f0 pb; split_ifs <;> omega

theorem gX_pe {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (j : ℕ) (hj : j < k / 2 - 2) :
    (∃ i, i + 1 < k - 2 ∧ gX k i = pa k j ∧ gX k (i + 1) = pb k j) ∨
    (∃ i, i + 1 < k - 2 ∧ gX k i = pb k j ∧ gX k (i + 1) = pa k j) := by
  by_cases hA : j + 3 < k / 2 ∧ j % 2 = 1
  · left
    refine ⟨j, by omega, ?_, ?_⟩
    · unfold gX pa; split_ifs <;> omega
    · unfold gX pb; split_ifs <;> omega
  by_cases hB : j + 3 < k / 2
  · right
    refine ⟨2 * ((k - 2) / 4) + (4 * (k / 4) - 4 - (2 * j + 2)) / 2, by omega, ?_, ?_⟩
    · unfold gX pb; split_ifs <;> omega
    · unfold gX pa; split_ifs <;> omega
  by_cases hC : k % 4 = 0
  · left
    refine ⟨2 * ((k - 2) / 4) - 1, by omega, ?_, ?_⟩
    · unfold gX pa; split_ifs <;> omega
    · unfold gX pb; split_ifs <;> omega
  · right
    refine ⟨2 * ((k - 2) / 4) - 1, by omega, ?_, ?_⟩
    · unfold gX pb; split_ifs <;> omega
    · unfold gX pa; split_ifs <;> omega

theorem pa_props {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (j : ℕ) (hj : j < k / 2 - 2) :
    pa k j ≠ pb k j ∧ pa k j ≠ 0 ∧ pa k j ≠ 3 ∧ pa k j ≠ 1 ∧ pa k j ≠ k - 1 ∧
    pb k j ≠ 0 ∧ pb k j ≠ 3 ∧ pb k j ≠ 1 ∧ pb k j ≠ k - 1 := by
  unfold pa pb; split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem pa_uniq {k : ℕ} (hk : k % 2 = 0) (h6 : 6 ≤ k) (n : ℕ) (hn : n < k) (h0 : n ≠ 0)
    (h3 : n ≠ 3) (h1 : n ≠ 1) (hk1 : n ≠ k - 1) :
    (if n % 2 = 0 then (if n + 4 = k ∨ n + 2 = k then k / 2 - 3 else (n - 2) / 2)
      else (n - 5) / 2) < k / 2 - 2 ∧
    (pa k (if n % 2 = 0 then (if n + 4 = k ∨ n + 2 = k then k / 2 - 3 else (n - 2) / 2)
      else (n - 5) / 2) = n ∨
     pb k (if n % 2 = 0 then (if n + 4 = k ∨ n + 2 = k then k / 2 - 3 else (n - 2) / 2)
      else (n - 5) / 2) = n) ∧
    ∀ j < k / 2 - 2, (pa k j = n ∨ pb k j = n) →
      j = (if n % 2 = 0 then (if n + 4 = k ∨ n + 2 = k then k / 2 - 3 else (n - 2) / 2)
        else (n - 5) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold pa pb; split_ifs <;> omega
  · intro j hj hx
    unfold pa pb at hx; split_ifs at hx ⊢ <;> omega

theorem famS (k : ℕ) [NeZero k] (hk : k % 2 = 0) (h6 : 6 ≤ k) :
    PathSys (famP k) [toF k 0, toF k 1] (mlist k (k - 2) (f0 k))
      (toF k 0) (toF k 1) (toF k 3) (toF k (k - 1)) := by
  refine ⟨rfl, by simp, ?_, ?_, pair_nodup (by omega) (by omega) (by omega),
    mlist_nodup (fun i _ => f0_lt h6) (f0_inj hk h6), ?_, ?_,
    pair_chain hk h6 (by omega) (by omega) (by unfold StepN isP; omega),
    mlist_chain _ (fun i hi => stepN_step hk h6 (f0_lt h6) (f0_lt h6) (f0_step hk h6 i hi)), ?_⟩
  · rw [mlist_head _ (by omega)]
    have : f0 k 0 = 3 := by unfold f0; split_ifs <;> omega
    rw [this]
  · rw [mlist_last _ (by omega)]
    have : f0 k (k - 2 - 1) = k - 1 := by unfold f0; split_ifs <;> omega
    rw [this]
  · intro z
    have hz := z.2
    by_cases h : z.val ≤ 1
    · left; rw [mem_pair_toF (by omega) (by omega)]; omega
    · right
      obtain ⟨i, hi, he⟩ := f0_cov hk h6 z.val hz (by omega)
      exact mem_mlist.mpr ⟨i, hi, fin_eq_toF he.symm⟩
  · intro z h1 h2
    rw [mem_pair_toF (by omega) (by omega)] at h1
    obtain ⟨i, hi, rfl⟩ := mem_mlist.mp h2
    rw [toF_val (f0_lt h6)] at h1
    have := f0_ge h6 i
    omega
  · intro e he
    obtain ⟨j, hj, rfl⟩ := mem_famP.mp he
    right; right; left
    obtain ⟨i, hi, h1, h2⟩ := f0_pe hk h6 j hj
    exact mlist_adj i hi h1 h2

theorem famX (k : ℕ) [NeZero k] (hk : k % 2 = 0) (h6 : 6 ≤ k) :
    PathSys (famP k) [toF k 0, toF k (k - 1)] (mlist k (k - 2) (gX k))
      (toF k 0) (toF k (k - 1)) (toF k 3) (toF k 1) := by
  refine ⟨rfl, by simp, ?_, ?_, pair_nodup (by omega) (by omega) (by omega),
    mlist_nodup (fun i hi => gX_lt hk h6 hi) (gX_inj hk h6), ?_, ?_,
    pair_chain hk h6 (by omega) (by omega) (by unfold StepN isP; omega),
    mlist_chain _ (fun i hi => stepN_step hk h6 (gX_lt hk h6 (by omega)) (gX_lt hk h6 (by omega))
      (gX_step hk h6 i hi)), ?_⟩
  · rw [mlist_head _ (by omega)]
    have : gX k 0 = 3 := by unfold gX; split_ifs <;> omega
    rw [this]
  · rw [mlist_last _ (by omega)]
    have : gX k (k - 2 - 1) = 1 := by unfold gX; split_ifs <;> omega
    rw [this]
  · intro z
    have hz := z.2
    by_cases h : z.val = 0 ∨ z.val + 1 = k
    · left; rw [mem_pair_toF (by omega) (by omega)]; omega
    · right
      obtain ⟨i, hi, he⟩ := gX_cov hk h6 z.val (by omega) (by omega)
      exact mem_mlist.mpr ⟨i, hi, fin_eq_toF he.symm⟩
  · intro z h1 h2
    rw [mem_pair_toF (by omega) (by omega)] at h1
    obtain ⟨i, hi, rfl⟩ := mem_mlist.mp h2
    rw [toF_val (gX_lt hk h6 hi)] at h1
    have := gX_range hk h6 hi
    omega
  · intro e he
    obtain ⟨j, hj, rfl⟩ := mem_famP.mp he
    right; right
    rcases gX_pe hk h6 j hj with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩
    · left; exact mlist_adj i hi h1 h2
    · right; exact mlist_adj i hi h1 h2

theorem famPairing (k : ℕ) [NeZero k] (hk : k % 2 = 0) (h6 : 6 ≤ k) :
    MildHamilton.Main.IsCyclePairing ({toF k 0, toF k 3} : Finset (Fin k))
      {toF k 1, toF k (k - 1)} (famP k) := by
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  have h3 : 3 < k := by omega
  have hk1 : k - 1 < k := by omega
  constructor
  · intro e he
    obtain ⟨j, hj, rfl⟩ := mem_famP.mp he
    have ha := pa_lt (k := k) (j := j) h6
    have hb := pb_lt (k := k) (j := j) h6
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := pa_props hk h6 j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, toF_inj ha hb, toF_inj ha h0,
      toF_inj ha h3, toF_inj ha h1, toF_inj ha hk1, toF_inj hb h0, toF_inj hb h3, toF_inj hb h1,
      toF_inj hb hk1]
    omega
  · intro x hxA hxB
    obtain ⟨n, hn, rfl⟩ : ∃ n < k, x = toF k n := ⟨x.val, x.2, (fin_eq_toF rfl).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, toF_inj hn h0, toF_inj hn h3,
      toF_inj hn h1, toF_inj hn hk1, not_or] at hxA hxB
    have key : ∀ j, (toF k (pa k j) = toF k n ∨ toF k (pb k j) = toF k n) ↔
        (pa k j = n ∨ pb k j = n) := fun j => by
      rw [toF_inj (pa_lt h6) hn, toF_inj (pb_lt h6) hn]
    obtain ⟨u1, u2, u3⟩ := pa_uniq hk h6 n hn hxA.1 hxA.2 hxB.1 hxB.2
    refine ⟨_, ⟨mem_famP.mpr ⟨_, u1, rfl⟩, (key _).mpr u2⟩, ?_⟩
    rintro e ⟨he, hx⟩
    obtain ⟨j, hj, rfl⟩ := mem_famP.mp he
    rw [u3 j hj ((key j).mp hx)]

end fam

end MHx_CMP



namespace MHx_CMP

theorem pairing_ne {k : ℕ} {A B : Finset (Fin k)} {P : Finset (Fin k × Fin k)}
    (hp : IsCyclePairing A B P) : ∀ e ∈ P, e.1 ≠ e.2 := fun e he => (hp.1 e he).1

theorem pairing_anti {k : ℕ} {A B : Finset (Fin k)} {P : Finset (Fin k × Fin k)}
    (hp : IsCyclePairing A B P) : ∀ e ∈ P, (e.2, e.1) ∉ P := by
  intro e he he'
  obtain ⟨hne, h1A, h1B, _, _⟩ := hp.1 e he
  have := (hp.2 e.1 h1A h1B).unique ⟨he, Or.inl rfl⟩ ⟨he', Or.inr rfl⟩
  exact hne (congrArg Prod.fst this)

theorem sys4S : PathSys (∅ : Finset (Fin 4 × Fin 4)) [0, 1] [2, 3] 0 1 2 3 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    List.isChain_cons_cons.mpr ⟨by unfold Step; decide, List.IsChain.singleton _⟩,
    List.isChain_cons_cons.mpr ⟨by unfold Step; decide, List.IsChain.singleton _⟩,
    by simp⟩

theorem sys4X : PathSys (∅ : Finset (Fin 4 × Fin 4)) [0, 3] [2, 1] 0 3 2 1 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    List.isChain_cons_cons.mpr ⟨by unfold Step; decide, List.IsChain.singleton _⟩,
    List.isChain_cons_cons.mpr ⟨by unfold Step; decide, List.IsChain.singleton _⟩,
    by simp⟩

def Goal (k : ℕ) [NeZero k] : Prop :=
    ∃ (P : Finset (Fin k × Fin k)) (a1 a2 b1 b2 : Fin k),
      a1 ≠ a2 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ b1 ≠ b2 ∧
      IsCyclePairing {a1, a2} {b1, b2} P ∧
      ∀ {V : Type*} [DecidableEq V] (r : V → V → Prop), (∀ x y, r x y → r y x) →
        ∀ (c : Fin k → V), Function.Injective c → (∀ i : Fin k, r (c i) (c (finRotate k i))) →
        ∀ Q : Fin k × Fin k → List V, (∀ e ∈ P, IsRPath r (c e.1) (c e.2) (Q e)) →
          (∀ e ∈ P, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∉ Set.range c) →
          (∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → List.Disjoint (MildHamilton.Main.interior (Q e))
            (MildHamilton.Main.interior (Q e'))) →
          IsComparator r (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset)
            {c a1, c a2} {c b1, c b2}

theorem case4 : Goal 4 := by
  have hp : IsCyclePairing ({0, 2} : Finset (Fin 4)) {1, 3} ∅ := by
    refine ⟨by simp, ?_⟩
    intro x hA hB
    fin_cases x <;> simp at hA hB
  refine ⟨∅, 0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, hp, ?_⟩
  intro V _ r hsymm c hinj hcyc Q hQ hR hD
  exact comparator_of_sys (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (pairing_ne hp) (pairing_anti hp) sys4S sys4X hsymm c hinj hcyc Q hQ hR hD

end MHx_CMP

open MHx_CMP in
theorem solution (k : ℕ) [NeZero k] (hk : Even k) (h4 : 4 ≤ k) :
    ∃ (P : Finset (Fin k × Fin k)) (a1 a2 b1 b2 : Fin k),
      a1 ≠ a2 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ b1 ≠ b2 ∧
      IsCyclePairing {a1, a2} {b1, b2} P ∧
      ∀ {V : Type*} [DecidableEq V] (r : V → V → Prop), (∀ x y, r x y → r y x) →
        ∀ (c : Fin k → V), Function.Injective c → (∀ i : Fin k, r (c i) (c (finRotate k i))) →
        ∀ Q : Fin k × Fin k → List V, (∀ e ∈ P, IsRPath r (c e.1) (c e.2) (Q e)) →
          (∀ e ∈ P, ∀ x ∈ MildHamilton.Main.interior (Q e), x ∉ Set.range c) →
          (∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → List.Disjoint (MildHamilton.Main.interior (Q e))
            (MildHamilton.Main.interior (Q e'))) →
          IsComparator r (Finset.univ.image c ∪ P.biUnion fun e => (Q e).toFinset)
            {c a1, c a2} {c b1, c b2} := by
  have hk2 : k % 2 = 0 := Nat.even_iff.mp hk
  rcases (show k = 4 ∨ 6 ≤ k by omega) with rfl | h6
  · exact case4
  · have hp := famPairing k hk2 h6
    have d : ∀ a b : ℕ, a < k → b < k → a ≠ b → toF k a ≠ toF k b := fun a b ha hb h e =>
      h ((toF_inj ha hb).mp e)
    refine ⟨famP k, toF k 0, toF k 3, toF k 1, toF k (k - 1), d _ _ (by omega) (by omega) (by omega),
      d _ _ (by omega) (by omega) (by omega), d _ _ (by omega) (by omega) (by omega),
      d _ _ (by omega) (by omega) (by omega), d _ _ (by omega) (by omega) (by omega),
      d _ _ (by omega) (by omega) (by omega), hp, ?_⟩
    intro V _ r hsymm c hinj hcyc Q hQ hR hD
    exact comparator_of_sys (d _ _ (by omega) (by omega) (by omega))
      (d _ _ (by omega) (by omega) (by omega)) (d _ _ (by omega) (by omega) (by omega))
      (d _ _ (by omega) (by omega) (by omega)) (d _ _ (by omega) (by omega) (by omega))
      (d _ _ (by omega) (by omega) (by omega)) (pairing_ne hp) (pairing_anti hp)
      (famS k hk2 h6) (famX k hk2 h6) hsymm c hinj hcyc Q hQ hR hD

