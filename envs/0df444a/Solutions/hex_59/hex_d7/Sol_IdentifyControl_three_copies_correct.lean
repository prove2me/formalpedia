-- Prove2me | solution 1 for IdentifyControl.three_copies_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:32.002369+00:00
-- url     : https://prove2.me/submissions/43c1d7be-ee42-40a6-8dfa-8c718092bbc2

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies

set_option autoImplicit false

-- ===== Solutions/IC46A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A walk from `u` to `w` given by its list of arcs. -/
def IsWalk (G : Digraph V E) : V → V → List E → Prop
  | u, w, [] => u = w
  | u, w, a :: l => G.tail a = u ∧ IsWalk G (G.head a) w l

variable (G : Digraph V E)

@[simp] lemma isWalk_nil {u w : V} : IsWalk G u w [] ↔ u = w := Iff.rfl

@[simp] lemma isWalk_cons {u w : V} {a : E} {l : List E} :
    IsWalk G u w (a :: l) ↔ G.tail a = u ∧ IsWalk G (G.head a) w l := Iff.rfl

lemma isWalk_append {u w : V} {l₁ l₂ : List E} :
    IsWalk G u w (l₁ ++ l₂) ↔ ∃ x, IsWalk G u x l₁ ∧ IsWalk G x w l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨h1, x, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨h1, x, h2, h3⟩

lemma IsWalk.append {u x w : V} {l₁ l₂ : List E} (h₁ : IsWalk G u x l₁) (h₂ : IsWalk G x w l₂) :
    IsWalk G u w (l₁ ++ l₂) := (isWalk_append G).2 ⟨x, h₁, h₂⟩

lemma isWalk_single {a : E} : IsWalk G (G.tail a) (G.head a) [a] := by simp

/-- reachability -/
def Reach (u w : V) : Prop := ∃ l, IsWalk G u w l

lemma Reach.refl (u : V) : Reach G u u := ⟨[], rfl⟩

lemma Reach.trans {u v w : V} (h₁ : Reach G u v) (h₂ : Reach G v w) : Reach G u w := by
  obtain ⟨l₁, h₁⟩ := h₁; obtain ⟨l₂, h₂⟩ := h₂; exact ⟨_, h₁.append G h₂⟩

lemma Reach.arc (a : E) : Reach G (G.tail a) (G.head a) := ⟨[a], isWalk_single G⟩

lemma IsWalk.reach_of_mem {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l) :
    Reach G u (G.tail a) ∧ Reach G (G.head a) w := by
  induction l generalizing u with
  | nil => simp at ha
  | cons b l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.1 ▸ Reach.refl G _, ⟨l, h.2⟩⟩
    · obtain ⟨h1, h2⟩ := ih h.2 ha
      exact ⟨(h.1 ▸ Reach.arc G b).trans G h1, h2⟩

lemma IsWalk.start_eq {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    ∃ a l', l = a :: l' ∧ G.tail a = u := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l' => exact ⟨a, l', rfl, h.1⟩

lemma IsWalk.take_get {u w : V} {l : List E} (h : IsWalk G u w l) (j : ℕ) (hj : j < l.length) :
    IsWalk G u (G.tail l[j]) (l.take j) := by
  induction l generalizing u j with
  | nil => simp at hj
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases j with
    | zero => simp [h.1]
    | succ j =>
      simp only [List.take_succ_cons, isWalk_cons, List.getElem_cons_succ]
      exact ⟨h.1, ih h.2 j (by simpa using hj)⟩

lemma IsWalk.drop_get {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    IsWalk G (G.tail l[i]) w (l.drop i) := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero => simp [h.1, h.2]
    | succ i =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.chain {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i + 1 < l.length) :
    G.head l[i] = G.tail l[i + 1] := by
  induction l generalizing u i with
  | nil => simp at hi
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons b l' => simp [h.2.1]
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact ih h.2 i (by simpa using hi)

lemma IsWalk.last {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    G.head (l.getLast hl) = w := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [isWalk_cons] at h
    cases l with
    | nil => simpa using h.2
    | cons b l' => rw [List.getLast_cons (by simp)]; exact ih h.2 (by simp)

lemma IsWalk.tail_first {u w : V} {l : List E} (h : IsWalk G u w l) (hl : 0 < l.length) :
    G.tail l[0] = u := by
  cases l with
  | nil => simp at hl
  | cons a l => exact h.1

/-- A closed nonempty walk whose tails are pairwise distinct is a directed cycle. -/
lemma cycle_of_closed_nodup {u : V} {l : List E} (h : IsWalk G u u l) (hl : l ≠ [])
    (hnd : (l.map G.tail).Nodup) : G.IsDirectedCycle l.toFinset := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨l.length, by simp⟩
  refine ⟨m, fun i => G.tail (l[i.val]'(by omega)), fun i => l[i.val]'(by omega), ?_, ?_, ?_⟩
  · intro i j hij
    simp only at hij
    have := (List.Nodup.getElem_inj_iff hnd (i := i.val) (j := j.val)
      (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using hij)
    exact Fin.ext this
  · intro i
    refine ⟨rfl, ?_⟩
    by_cases hi : i.val + 1 < m + 1
    · have hv : ((i + 1 : Fin (m+1)) : ℕ) = i.val + 1 := by
        rw [Fin.val_add_one_of_lt']; omega
      simp only [hv]
      exact h.chain G i.val (by omega)
    · have hi' : i.val = m := by omega
      have hv : ((i + 1 : Fin (m+1)) : ℕ) = 0 := by
        rw [Fin.val_add_one]; split_ifs with hh
        · rfl
        · exfalso; apply hh; ext; simp [hi']
      simp only [hv]
      rw [h.tail_first G (by omega)]
      have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simpa [hm, hi'] using this
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

/-- In a DAG there is no closed nonempty walk. -/
lemma closed_walk_nil (hG : G.IsDAG) : ∀ (n : ℕ) {u : V} {l : List E}, l.length = n →
    IsWalk G u u l → l = [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u l hn h
  by_contra hl
  by_cases hnd : (l.map G.tail).Nodup
  · exact hG _ (cycle_of_closed_nodup G h hl hnd)
  · rw [List.nodup_iff_injective_get] at hnd
    simp only [Function.Injective, not_forall] at hnd
    obtain ⟨i, j, hij, hne⟩ := hnd
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    -- wlog i < j
    have key : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
        G.tail l[i] = G.tail l[j] → False := by
      intro i j hi hj hij' heq
      have hw := (h.take_get G j hj)
      have hw2 := hw.drop_get G i (by simp; omega)
      simp only [List.getElem_take] at hw2
      rw [heq] at hw2
      have hlen : ((l.take j).drop i).length = j - i := by simp; omega
      have := ih (j - i) (by omega) (hlen.trans rfl) hw2
      have : ((l.take j).drop i).length = 0 := by rw [this]; rfl
      omega
    have hi := i.2; have hj := j.2
    simp only [List.length_map] at hi hj
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact key i j hi hj h1 hij
    · exact hne (Fin.ext h1)
    · exact key j i hj hi h1 hij.symm

lemma not_reach_of_arc (hG : G.IsDAG) (a : E) : ¬ Reach G (G.head a) (G.tail a) := by
  rintro ⟨l, hl⟩
  have := closed_walk_nil G hG _ rfl (show IsWalk G (G.tail a) (G.tail a) (a :: l) from ⟨rfl, hl⟩)
  simp at this

/-- A potential strictly increasing along arcs. -/
noncomputable def psi (v : V) : ℕ := by
  classical exact (Finset.univ.filter (fun u => Reach G u v)).card

lemma psi_mono {v w : V} (h : Reach G v w) : psi G v ≤ psi G w := by
  classical
  unfold psi
  apply Finset.card_le_card
  intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hu; exact hu.trans G h

lemma psi_lt_arc (hG : G.IsDAG) (a : E) : psi G (G.tail a) < psi G (G.head a) := by
  classical
  unfold psi
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨G.head a, by simp [Reach.refl], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_reach_of_arc G hG a
  · intro u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hu; exact hu.trans G (Reach.arc G a)

lemma psi_lt_of_walk (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) (hl : l ≠ []) :
    psi G u < psi G w := by
  obtain ⟨a, l', rfl, ha⟩ := h.start_eq G hl
  rw [← ha]
  exact lt_of_lt_of_le (psi_lt_arc G hG a) (psi_mono G ⟨l', h.2⟩)

lemma psi_le_of_reach {u w : V} (h : Reach G u w) : psi G u ≤ psi G w := psi_mono G h

lemma reach_antisymm (hG : G.IsDAG) {u w : V} (h1 : Reach G u w) (h2 : Reach G w u) : u = w := by
  obtain ⟨l, hl⟩ := h1
  by_cases hnil : l = []
  · subst hnil; exact hl
  · have := psi_lt_of_walk G hG hl hnil
    have := psi_le_of_reach G h2
    omega

/-- vertex list of a walk from `u` -/
def verts (u : V) (l : List E) : List V := u :: l.map G.head

lemma IsWalk.pairwise_psi (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    (verts G u l).Pairwise (fun x y => psi G x < psi G y) := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have ih' := ih h.2
    simp only [verts, List.map_cons] at ih' ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, ih'⟩
    intro y hy
    rw [← h.1]
    have hreach : Reach G (G.head a) y := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Reach.refl G _
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact (h.2.reach_of_mem G hb).1.trans G (Reach.arc G b)
    exact lt_of_lt_of_le (psi_lt_arc G hG a) (psi_mono G hreach)

lemma IsWalk.verts_nodup (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    (verts G u l).Nodup := by
  have := h.pairwise_psi G hG
  exact this.imp (fun hxy => by intro heq; rw [heq] at hxy; exact lt_irrefl _ hxy)

lemma IsWalk.nodup (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) : l.Nodup := by
  have := h.verts_nodup G hG
  simp only [verts, List.nodup_cons] at this
  exact List.Nodup.of_map _ this.2

lemma IsWalk.getElem_verts {u w : V} {l : List E} (h : IsWalk G u w l) (i : ℕ) (hi : i < l.length) :
    G.tail l[i] = (verts G u l)[i]'(by simp [verts]; omega) := by
  cases i with
  | zero => simp [verts, h.tail_first G hi]
  | succ i =>
    simp only [verts, List.getElem_cons_succ, List.getElem_map]
    exact (h.chain G i hi).symm

lemma IsWalk.isPath (hG : G.IsDAG) {u w : V} {l : List E} (h : IsWalk G u w l) :
    G.IsPath u w l.toFinset := by
  have hnd := h.verts_nodup G hG
  have hlen : (verts G u l).length = l.length + 1 := by simp [verts]
  refine ⟨l.length, fun i => (verts G u l)[i.val]'(by omega), fun i => l[i.val], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  · simp [verts]
  · simp only [Fin.val_last]
    by_cases hl : l = []
    · subst hl; simpa [verts] using h
    · have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simp only [verts]
      rw [List.getElem_cons]
      split_ifs with h0
      · exfalso; apply hl; exact List.length_eq_zero_iff.1 h0
      · simp only [List.getElem_map]
        convert this using 3
  · intro i
    refine ⟨h.getElem_verts G i.val i.2, ?_⟩
    simp [verts]
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

lemma isWalk_ofFn : ∀ (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E),
    (∀ i : Fin m, G.tail (a i) = v i.castSucc ∧ G.head (a i) = v i.succ) →
    IsWalk G (v 0) (v (Fin.last m)) (List.ofFn a) := by
  intro m
  induction m with
  | zero => intro v a _; simp
  | succ m ih =>
    intro v a ha
    rw [List.ofFn_succ, isWalk_cons]
    refine ⟨(ha 0).1, ?_⟩
    have := ih (fun i => v i.succ) (fun i => a i.succ) (fun i => by
      refine ⟨?_, (ha i.succ).2⟩
      rw [(ha i.succ).1]; rfl)
    rw [(ha 0).2]
    simpa using this

lemma IsPath.walk {u w : V} {P : Finset E} (h : G.IsPath u w P) :
    ∃ l, IsWalk G u w l ∧ l.toFinset = P := by
  obtain ⟨m, v, a, _, hv0, hvl, ha, rfl⟩ := h
  refine ⟨List.ofFn a, ?_, ?_⟩
  · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
  · ext e; simp [List.mem_ofFn]

end IC46

end

-- ===== Solutions/IC411A.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC411

open IC46

section general

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

lemma isPath_of_walk {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    G.IsPath u w l.toFinset := by
  have hlen : (verts G u l).length = l.length + 1 := by simp [verts]
  refine ⟨l.length, fun i => (verts G u l)[i.val]'(by omega), fun i => l[i.val], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  · simp [verts]
  · simp only [Fin.val_last]
    by_cases hl : l = []
    · subst hl; simpa [verts] using h
    · have := h.last G hl
      rw [List.getLast_eq_getElem] at this
      simp only [verts]
      rw [List.getElem_cons]
      split_ifs with h0
      · exfalso; apply hl; exact List.length_eq_zero_iff.1 h0
      · simp only [List.getElem_map]
        convert this using 3
  · intro i
    refine ⟨h.getElem_verts G i.val i.2, ?_⟩
    simp [verts]
  · ext a
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _

lemma isPath_iff {u w : V} {P : Finset E} :
    G.IsPath u w P ↔ ∃ l, IsWalk G u w l ∧ (verts G u l).Nodup ∧ l.toFinset = P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨List.ofFn a, ?_, ?_, ?_⟩
    · rw [← hv0, ← hvl]; exact isWalk_ofFn G m v a ha
    · have : verts G u (List.ofFn a) = List.ofFn v := by
        rw [List.ofFn_succ, verts, List.map_ofFn, hv0]
        congr 1
        congr 1
        funext i
        simp [Function.comp, (ha i).2]
      rw [this]; exact List.nodup_ofFn.mpr hinj
    · ext e; simp [List.mem_ofFn]
  · rintro ⟨l, hw, hnd, rfl⟩; exact isPath_of_walk G hw hnd

/-- identifying sets for `X^path`, phrased with arc sets -/
def Ident (s t : V) (S : Finset E) : Prop :=
  ∀ P Q, G.IsPath s t P → G.IsPath s t Q → P ≠ Q → ∃ e ∈ S, ¬ (e ∈ P ↔ e ∈ Q)

lemma indicator_ne_iff (P Q : Finset E) (e : E) :
    Digraph.indicator P e ≠ Digraph.indicator Q e ↔ ¬ (e ∈ P ↔ e ∈ Q) := by
  unfold Digraph.indicator
  by_cases hP : e ∈ P <;> by_cases hQ : e ∈ Q <;> simp [hP, hQ]

lemma indicator_inj {P Q : Finset E} (h : Digraph.indicator P = Digraph.indicator Q) : P = Q := by
  ext e
  have := (indicator_ne_iff P Q e).not.1 (by rw [h]; simp)
  tauto

lemma ident_iff (s t : V) (S : Finset E) : IsIdentifying (G.Xpath s t) S ↔ Ident G s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e, he, hx⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ (fun h' => hne (indicator_inj h'))
    exact ⟨e, he, (indicator_ne_iff P Q e).1 hx⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h P Q hP hQ (fun h' => hne (by rw [h']))
    exact ⟨e, he, (indicator_ne_iff P Q e).2 hx⟩

section transport

variable {E₂ : Type} [DecidableEq E₂] (G₂ : Digraph V E₂) (f : E ≃ E₂)
  (ht : ∀ x, G₂.tail (f x) = G.tail x) (hh : ∀ x, G₂.head (f x) = G.head x)
include ht hh

lemma isPath_map {u w : V} {P : Finset E} :
    G₂.IsPath u w (P.map f.toEmbedding) ↔ G.IsPath u w P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, hP⟩
    refine ⟨m, v, fun i => f.symm (a i), hinj, hv0, hvl, ?_, ?_⟩
    · intro i
      have h1 := ht (f.symm (a i)); have h2 := hh (f.symm (a i))
      simp only [Equiv.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]; exact ha i
    · ext e
      have := congrArg (fun F => f e ∈ F) hP
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image,
        Finset.mem_univ, true_and, eq_iff_iff] at this
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [this]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨m, v, fun i => f (a i), hinj, hv0, hvl, ?_, ?_⟩
    · intro i; rw [ht, hh]; exact ha i
    · ext e; simp [Finset.mem_map_equiv]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩

lemma ident_map (s t : V) (S : Finset E) :
    Ident G₂ s t (S.map f.toEmbedding) ↔ Ident G s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map f.toEmbedding) (Q.map f.toEmbedding)
      ((isPath_map G G₂ f ht hh).2 hP) ((isPath_map G G₂ f ht hh).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    have eP : P₂ = (P₂.map f.symm.toEmbedding).map f.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    have eQ : Q₂ = (Q₂.map f.symm.toEmbedding).map f.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    rw [eP] at hP; rw [eQ] at hQ
    obtain ⟨e, he, hx⟩ := h _ _ ((isPath_map G G₂ f ht hh).1 hP) ((isPath_map G G₂ f ht hh).1 hQ)
      (fun h' => hne (by rw [eP, eQ, h']))
    refine ⟨f e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

end transport

/-! Local structure of a walk with distinct vertices. -/

lemma walk_tails {u w : V} {l : List E} (h : IsWalk G u w l) :
    l.map G.tail = (verts G u l).dropLast := by
  induction l generalizing u with
  | nil => simp [verts]
  | cons a l ih =>
    rw [isWalk_cons] at h
    have := ih h.2
    show G.tail a :: l.map G.tail = (u :: (G.head a :: l.map G.head)).dropLast
    rw [List.dropLast_cons_of_ne_nil (by simp), this, h.1]
    rfl

lemma uniq_tail {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup)
    {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : G.tail a = G.tail b) : a = b := by
  have : (l.map G.tail).Nodup := by
    rw [walk_tails G h]; exact hnd.sublist (List.dropLast_sublist _)
  exact List.inj_on_of_nodup_map this ha hb hab

lemma uniq_head {u : V} {l : List E} (hnd : (verts G u l).Nodup)
    {a b : E} (ha : a ∈ l) (hb : b ∈ l) (hab : G.head a = G.head b) : a = b := by
  have : (l.map G.head).Nodup := by
    simp only [verts, List.nodup_cons] at hnd; exact hnd.2
  exact List.inj_on_of_nodup_map this ha hb hab

lemma succ_arc {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l)
    (hw : G.head a ≠ w) : ∃ b ∈ l, G.tail b = G.head a := by
  induction l generalizing u with
  | nil => simp at ha
  | cons c l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · cases l with
      | nil => exact absurd h.2 hw
      | cons d l =>
        rw [isWalk_cons] at h
        exact ⟨d, by simp, h.2.1⟩
    · obtain ⟨b, hb, hb'⟩ := ih h.2 ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

lemma pred_arc {u w : V} {l : List E} (h : IsWalk G u w l) {a : E} (ha : a ∈ l)
    (hu : G.tail a ≠ u) : ∃ b ∈ l, G.head b = G.tail a := by
  induction l generalizing u with
  | nil => simp at ha
  | cons c l ih =>
    rw [isWalk_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact absurd h.1 hu
    · by_cases hc : G.tail a = G.head c
      · exact ⟨c, by simp, hc.symm⟩
      · obtain ⟨b, hb, hb'⟩ := ih h.2 ha hc
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

lemma noLoop {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
    ∀ a ∈ l, G.tail a ≠ G.head a := by
  induction l generalizing u with
  | nil => simp
  | cons c l ih =>
    rw [isWalk_cons] at h
    have hnd' : (u :: verts G (G.head c) l).Nodup := hnd
    rw [List.nodup_cons] at hnd'
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [h.1]; intro h'; apply hnd'.1; rw [h']; simp [verts]
    · exact ih h.2 hnd'.2 a ha

end general

/-! ## The bundle gadget -/

section bundle

variable (I : CompletionInst)

/-- an original node of `D` inside `D'` -/
def gι (v : Fin I.G.n) : Fin (I.G.n + 2 * I.G.arcs.length) := Fin.castAdd _ v
/-- the node `u_j` -/
def gU (j : Fin I.G.arcs.length) : Fin (I.G.n + 2 * I.G.arcs.length) :=
  ⟨I.G.n + 2 * j.val, by have := j.isLt; omega⟩
/-- the node `v_j` -/
def gW (j : Fin I.G.arcs.length) : Fin (I.G.n + 2 * I.G.arcs.length) :=
  ⟨I.G.n + 2 * j.val + 1, by have := j.isLt; omega⟩

/-- `D'` with arcs indexed by `Fin m × Fin 5` -/
def H : Digraph (Fin (I.G.n + 2 * I.G.arcs.length)) (Fin I.G.arcs.length × Fin 5) :=
  ⟨fun x => (bundleArc I.G I.Ebar x.1 x.2).1, fun x => (bundleArc I.G I.Ebar x.1 x.2).2⟩

/-- `D` -/
abbrev D := I.G.toDigraph

variable {I}

@[simp] lemma gι_inj {v v' : Fin I.G.n} : gι I v = gι I v' ↔ v = v' := by
  simp [gι, Fin.ext_iff]
@[simp] lemma gU_inj {j j' : Fin I.G.arcs.length} : gU I j = gU I j' ↔ j = j' := by
  simp [gU, Fin.ext_iff]
@[simp] lemma gW_inj {j j' : Fin I.G.arcs.length} : gW I j = gW I j' ↔ j = j' := by
  simp [gW, Fin.ext_iff]
@[simp] lemma gι_ne_gU {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gι I v ≠ gU I j := by
  simp only [gι, gU, ne_eq, Fin.ext_iff, Fin.val_castAdd]; have := v.isLt; omega
@[simp] lemma gU_ne_gι {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gU I j ≠ gι I v :=
  fun h => gι_ne_gU h.symm
@[simp] lemma gι_ne_gW {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gι I v ≠ gW I j := by
  simp only [gι, gW, ne_eq, Fin.ext_iff, Fin.val_castAdd]; have := v.isLt; omega
@[simp] lemma gW_ne_gι {v : Fin I.G.n} {j : Fin I.G.arcs.length} : gW I j ≠ gι I v :=
  fun h => gι_ne_gW h.symm
@[simp] lemma gU_ne_gW {j j' : Fin I.G.arcs.length} : gU I j ≠ gW I j' := by
  simp only [gU, gW, ne_eq, Fin.ext_iff]; omega
@[simp] lemma gW_ne_gU {j j' : Fin I.G.arcs.length} : gW I j ≠ gU I j' :=
  fun h => gU_ne_gW h.symm

lemma H_tail_in {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) (r : Fin 5) :
    (H I).tail (j, r) = ![gι I ((D I).tail j), gι I ((D I).tail j), gU I j, gU I j, gW I j] r := by
  simp only [H, bundleArc, hj, if_true]
  fin_cases r <;> rfl

lemma H_head_in {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) (r : Fin 5) :
    (H I).head (j, r) = ![gU I j, gW I j, gW I j, gι I ((D I).head j), gι I ((D I).head j)] r := by
  simp only [H, bundleArc, hj, if_true]
  fin_cases r <;> rfl

lemma H_tail_out {j : Fin I.G.arcs.length} (hj : j ∉ I.Ebar) (r : Fin 5) :
    (H I).tail (j, r) = if r = 0 then gι I ((D I).tail j) else gU I j := by
  simp only [H, bundleArc, hj, if_false]
  split_ifs <;> rfl

lemma H_head_out {j : Fin I.G.arcs.length} (hj : j ∉ I.Ebar) (r : Fin 5) :
    (H I).head (j, r) = if r = 0 then gι I ((D I).head j) else gU I j := by
  simp only [H, bundleArc, hj, if_false]
  split_ifs <;> rfl

/-- the partial inverse of `gι` -/
def ιinv (x : Fin (I.G.n + 2 * I.G.arcs.length)) : Option (Fin I.G.n) :=
  if h : x.val < I.G.n then some ⟨x.val, h⟩ else none

@[simp] lemma ιinv_gι (v : Fin I.G.n) : ιinv (gι I v) = some v := by
  simp [ιinv, gι]
@[simp] lemma ιinv_gU (j : Fin I.G.arcs.length) : ιinv (gU I j) = none := by
  simp [ιinv, gU]
@[simp] lemma ιinv_gW (j : Fin I.G.arcs.length) : ιinv (gW I j) = none := by
  have : ¬ (I.G.n + 2 * j.val + 1 < I.G.n) := by omega
  simp [ιinv, gW, this]

/-- the node of `D` that a node of `D'` hangs from -/
def orig (x : Fin (I.G.n + 2 * I.G.arcs.length)) : Fin I.G.n :=
  if h : x.val < I.G.n then ⟨x.val, h⟩
  else (D I).tail ⟨(x.val - I.G.n) / 2, by have := x.isLt; omega⟩

@[simp] lemma orig_gι (v : Fin I.G.n) : orig (gι I v) = v := by simp [orig, gι]
@[simp] lemma orig_gU (j : Fin I.G.arcs.length) : orig (gU I j) = (D I).tail j := by
  have : ¬ (gU I j).val < I.G.n := by simp [gU]
  have h2 : ((gU I j).val - I.G.n) / 2 = j.val := by simp [gU]
  simp only [orig, this, dif_neg, not_false_eq_true]
  congr 1; exact Fin.ext h2
@[simp] lemma orig_gW (j : Fin I.G.arcs.length) : orig (gW I j) = (D I).tail j := by
  have : ¬ (gW I j).val < I.G.n := by simp only [gW]; omega
  have h2 : ((gW I j).val - I.G.n) / 2 = j.val := by
    show (I.G.n + 2 * j.val + 1 - I.G.n) / 2 = j.val; omega
  simp only [orig, this, dif_neg, not_false_eq_true]
  congr 1; exact Fin.ext h2

/-- the arc of `D` emitted when the walk in `D'` re-enters an original node -/
def emit (a : Fin I.G.arcs.length × Fin 5) : Option (Fin I.G.arcs.length) :=
  if (a.1 ∈ I.Ebar ∧ (a.2 = 3 ∨ a.2 = 4)) ∨ (a.1 ∉ I.Ebar ∧ a.2 = 0) then some a.1 else none

/-- the projection of a walk of `D'` to `D` -/
def proj (l : List (Fin I.G.arcs.length × Fin 5)) : List (Fin I.G.arcs.length) := l.filterMap emit

lemma emit_head (a : Fin I.G.arcs.length × Fin 5) :
    ιinv ((H I).head a) = (emit a).map (D I).head := by
  obtain ⟨j, r⟩ := a
  by_cases hj : j ∈ I.Ebar
  · rw [H_head_in hj]; fin_cases r <;> simp [emit, hj]
  · rw [H_head_out hj]; fin_cases r <;> simp [emit, hj]

lemma emit_none (a : Fin I.G.arcs.length × Fin 5) (hloop : (H I).tail a ≠ (H I).head a)
    (he : emit a = none) : orig ((H I).head a) = orig ((H I).tail a) := by
  obtain ⟨j, r⟩ := a
  by_cases hj : j ∈ I.Ebar
  · rw [H_head_in hj, H_tail_in hj]; rw [H_head_in hj, H_tail_in hj] at hloop
    fin_cases r <;> simp_all [emit]
  · rw [H_head_out hj, H_tail_out hj]; rw [H_head_out hj, H_tail_out hj] at hloop
    fin_cases r <;> simp_all [emit]

lemma emit_some (a : Fin I.G.arcs.length × Fin 5) (j : Fin I.G.arcs.length) (he : emit a = some j) :
    (D I).tail j = orig ((H I).tail a) ∧ (D I).head j = orig ((H I).head a) := by
  obtain ⟨j', r⟩ := a
  have hj' : j' = j := by
    unfold emit at he; split_ifs at he; simpa using he
  subst hj'
  by_cases hj : j' ∈ I.Ebar
  · rw [H_head_in hj, H_tail_in hj]
    fin_cases r <;> simp_all [emit]
  · rw [H_head_out hj, H_tail_out hj]
    fin_cases r <;> simp_all [emit]

lemma mem_proj (l : List (Fin I.G.arcs.length × Fin 5)) (j : Fin I.G.arcs.length) :
    j ∈ proj l ↔ (j ∈ I.Ebar ∧ ((j, 3) ∈ l ∨ (j, 4) ∈ l)) ∨ (j ∉ I.Ebar ∧ (j, 0) ∈ l) := by
  simp only [proj, List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', r⟩, hm, he⟩
    unfold emit at he
    split_ifs at he with hc
    simp only [Option.some.injEq] at he
    subst he
    rcases hc with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · subst h2; exact Or.inl ⟨h1, Or.inl hm⟩
    · subst h2; exact Or.inl ⟨h1, Or.inr hm⟩
    · subst h2; exact Or.inr ⟨h1, hm⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, h2, by simp [emit, h1]⟩
    · exact ⟨_, h2, by simp [emit, h1]⟩
    · exact ⟨_, h2, by simp [emit, h1]⟩

lemma proj_walk : ∀ (l : List (Fin I.G.arcs.length × Fin 5)) (x : Fin (I.G.n + 2 * I.G.arcs.length))
    (w : Fin I.G.n), IsWalk (H I) x (gι I w) l → (∀ a ∈ l, (H I).tail a ≠ (H I).head a) →
    IsWalk (D I) (orig x) w (proj l) := by
  intro l
  induction l with
  | nil => intro x w h _; simp only [isWalk_nil] at h; subst h; simp [proj]
  | cons a l ih =>
    intro x w h hl
    rw [isWalk_cons] at h
    have ih' := ih _ w h.2 (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [proj, List.filterMap_cons]
    cases he : emit a with
    | none =>
      rw [emit_none a (hl a (by simp)) he, h.1] at ih'; exact ih'
    | some j =>
      obtain ⟨h1, h2⟩ := emit_some a j he
      rw [isWalk_cons]
      refine ⟨by rw [h1, h.1], ?_⟩
      rw [h2]; exact ih'

lemma verts_proj (l : List (Fin I.G.arcs.length × Fin 5)) (s : Fin I.G.n) :
    verts (D I) s (proj l) = (verts (H I) (gι I s) l).filterMap ιinv := by
  simp only [verts, List.filterMap_cons, ιinv_gι, List.filterMap_map, proj]
  congr 1
  rw [List.map_filterMap]
  congr 1
  funext a
  simp [Function.comp, emit_head]

lemma proj_path {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length × Fin 5)}
    (h : IsWalk (H I) (gι I s) (gι I t) l) (hnd : (verts (H I) (gι I s) l).Nodup) :
    (D I).IsPath s t (proj l).toFinset := by
  apply isPath_of_walk
  · have := proj_walk l _ t h (noLoop (H I) h hnd)
    simpa using this
  · rw [verts_proj]
    refine hnd.filterMap ?_
    intro a a' b ha ha'
    simp only [ιinv, Option.mem_def] at ha ha'
    split_ifs at ha ha'
    simp only [Option.some.injEq] at ha ha'
    have e1 := congrArg Fin.val ha
    have e2 := congrArg Fin.val ha'
    simp only at e1 e2
    exact Fin.ext (by omega)

/-- arcs of `D'` with a given tail/head -/
lemma tail_eq_U {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).tail b = gU I j) : b = (j, 2) ∨ b = (j, 3) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_tail_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_tail_out hj'] at h; fin_cases r <;> simp_all

lemma head_eq_U {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).head b = gU I j) : b = (j, 0) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_head_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_head_out hj'] at h; fin_cases r <;> simp_all

lemma tail_eq_W {j : Fin I.G.arcs.length} {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).tail b = gW I j) : b = (j, 4) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_tail_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_tail_out hj'] at h; fin_cases r <;> simp_all

lemma head_eq_W {j : Fin I.G.arcs.length} {b : Fin I.G.arcs.length × Fin 5}
    (h : (H I).head b = gW I j) : b = (j, 1) ∨ b = (j, 2) := by
  obtain ⟨j', r⟩ := b
  by_cases hj' : j' ∈ I.Ebar
  · rw [H_head_in hj'] at h; fin_cases r <;> simp_all
  · rw [H_head_out hj'] at h; fin_cases r <;> simp_all

/-- Inside a path of `D'`, the gadget `B_j` (`j ∈ Ē`) is traversed along one of the three
`u`-`v`-routes or not at all; the route is determined by the arcs `(u, u_j)` and `(v_j, v)`. -/
lemma gadget_det {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length × Fin 5)}
    (h : IsWalk (H I) (gι I s) (gι I t) l) (hnd : (verts (H I) (gι I s) l).Nodup)
    {j : Fin I.G.arcs.length} (hj : j ∈ I.Ebar) :
    ((j, 1) ∈ l ↔ (j, 0) ∉ l ∧ (j, 4) ∈ l) ∧ ((j, 2) ∈ l ↔ (j, 0) ∈ l ∧ (j, 4) ∈ l) ∧
      ((j, 3) ∈ l ↔ (j, 0) ∈ l ∧ (j, 4) ∉ l) := by
  have T := H_tail_in hj
  have Hd := H_head_in hj
  have f1 : ¬ ((j, 0) ∈ l ∧ (j, 1) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_tail (H I) h hnd a b (by rw [T, T]; rfl); simp at this
  have f2 : ¬ ((j, 3) ∈ l ∧ (j, 4) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_head (H I) hnd a b (by rw [Hd, Hd]; rfl); simp at this
  have f3 : ¬ ((j, 2) ∈ l ∧ (j, 3) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_tail (H I) h hnd a b (by rw [T, T]; rfl); simp at this
  have f4 : ¬ ((j, 1) ∈ l ∧ (j, 2) ∈ l) := fun ⟨a, b⟩ => by
    have := uniq_head (H I) hnd a b (by rw [Hd, Hd]; rfl); simp at this
  have e1 : (j, 0) ∈ l → (j, 2) ∈ l ∨ (j, 3) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rcases tail_eq_U hj hb' with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  have e2 : (j, 2) ∈ l → (j, 0) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rw [head_eq_U hj hb'] at hb; exact hb
  have e3 : (j, 2) ∈ l → (j, 4) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rw [tail_eq_W hb'] at hb; exact hb
  have e4 : (j, 1) ∈ l → (j, 4) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := succ_arc (H I) h a (by rw [Hd]; simp)
    rw [Hd] at hb'
    rw [tail_eq_W hb'] at hb; exact hb
  have e5 : (j, 3) ∈ l → (j, 0) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rw [head_eq_U hj hb'] at hb; exact hb
  have e6 : (j, 4) ∈ l → (j, 1) ∈ l ∨ (j, 2) ∈ l := fun a => by
    obtain ⟨b, hb, hb'⟩ := pred_arc (H I) h a (by rw [T]; simp)
    rw [T] at hb'
    rcases head_eq_W hb' with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  refine ⟨⟨fun p1 => ⟨fun p0 => f1 ⟨p0, p1⟩, e4 p1⟩, fun ⟨np0, p4⟩ => ?_⟩,
    ⟨fun p2 => ⟨e2 p2, e3 p2⟩, fun ⟨p0, p4⟩ => ?_⟩,
    ⟨fun p3 => ⟨e5 p3, fun p4 => f2 ⟨p3, p4⟩⟩, fun ⟨p0, np4⟩ => ?_⟩⟩
  · rcases e6 p4 with p1 | p2
    · exact p1
    · exact absurd (e2 p2) np0
  · rcases e1 p0 with p2 | p3
    · exact p2
    · exact absurd ⟨p3, p4⟩ f2
  · rcases e1 p0 with p2 | p3
    · exact absurd (e3 p2) np4
    · exact p3

end bundle

end IC411

end

-- ===== Solutions/ICT0.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace ICT

open IC46 IC411

section loc

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (G : Digraph V E)

/-- Local description of an `s`-`t`-path (for `s ≠ t`): unique in/out arcs, the right
behaviour at the end points, successor/predecessor closure, and a strictly increasing
potential (no cycle). -/
structure Loc (s t : V) (P : Finset E) : Prop where
  ne : s ≠ t
  ut : ∀ a ∈ P, ∀ b ∈ P, G.tail a = G.tail b → a = b
  uh : ∀ a ∈ P, ∀ b ∈ P, G.head a = G.head b → a = b
  st : ∃ a ∈ P, G.tail a = s
  nh : ∀ a ∈ P, G.head a ≠ s
  nt : ∀ a ∈ P, G.tail a ≠ t
  succ : ∀ a ∈ P, G.head a ≠ t → ∃ b ∈ P, G.tail b = G.head a
  pred : ∀ a ∈ P, G.tail a ≠ s → ∃ b ∈ P, G.head b = G.tail a
  pot : ∃ π : V → ℕ, ∀ a ∈ P, π (G.tail a) < π (G.head a)

lemma loc_of_isPath {s t : V} {P : Finset E} (hst : s ≠ t) (h : G.IsPath s t P) :
    Loc G s t P := by
  obtain ⟨l, hw, hnd, rfl⟩ := (isPath_iff G).1 h
  have hl : l ≠ [] := by
    rintro rfl; exact hst hw
  have hlen : (verts G s l).length = l.length + 1 := by simp [verts]
  refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact uniq_tail G hw hnd (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
  · intro a ha b hb hab
    exact uniq_head G hnd (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab
  · cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact ⟨a, by simp, hw.1⟩
  · intro a ha hs
    have h1 : (verts G s l).Nodup := hnd
    simp only [verts, List.nodup_cons] at h1
    apply h1.1
    rw [← hs]; exact List.mem_map_of_mem (List.mem_toFinset.1 ha)
  · intro a ha htl
    have h1 := walk_tails G hw
    have hlast : (verts G s l).getLast (by simp [verts]) = t := by
      have := hw.last G hl
      simp only [verts]
      rw [List.getLast_cons (by simpa using hl), List.getLast_map]
      exact this
    have hsplit := List.dropLast_append_getLast (l := verts G s l) (by simp [verts])
    have hnd2 := hnd
    rw [← hsplit, hlast, List.nodup_append] at hnd2
    have hmem : t ∈ (verts G s l).dropLast := by
      rw [← h1, ← htl]; exact List.mem_map_of_mem (List.mem_toFinset.1 ha)
    exact hnd2.2.2 t hmem t (by simp) rfl
  · intro a ha hat
    obtain ⟨b, hb, hb'⟩ := succ_arc G hw (List.mem_toFinset.1 ha) hat
    exact ⟨b, List.mem_toFinset.2 hb, hb'⟩
  · intro a ha has
    obtain ⟨b, hb, hb'⟩ := pred_arc G hw (List.mem_toFinset.1 ha) has
    exact ⟨b, List.mem_toFinset.2 hb, hb'⟩
  · refine ⟨fun v => (verts G s l).idxOf v, ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 ha)
    have h1 := hw.getElem_verts G i hi
    have h2 : G.head l[i] = (verts G s l)[i + 1]'(by omega) := by
      simp [verts]
    show List.idxOf _ _ < List.idxOf _ _
    rw [h1, h2, hnd.idxOf_getElem, hnd.idxOf_getElem]
    omega

/-- Following successors from a node yields a walk to `t` inside `P`. -/
lemma walk_to_t {s t : V} {P : Finset E} (h : Loc G s t P) (π : V → ℕ)
    (hπ : ∀ a ∈ P, π (G.tail a) < π (G.head a)) :
    ∀ (n : ℕ) (x : V), (P.filter (fun b => π x ≤ π (G.tail b))).card ≤ n →
      (x = s ∨ ∃ a ∈ P, G.head a = x) →
      ∃ l : List E, IsWalk G x t l ∧ (∀ b ∈ l, b ∈ P) ∧ ∀ v ∈ verts G x l, π x ≤ π v ∧
        (v ≠ x → π x < π v) := by
  intro n
  induction n with
  | zero =>
    intro x hx hxs
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], rfl, by simp, by simp [verts]⟩
    · exfalso
      obtain ⟨b, hb, hbx⟩ : ∃ b ∈ P, G.tail b = x := by
        rcases hxs with rfl | ⟨a, ha, rfl⟩
        · exact h.st
        · exact h.succ a ha hxt
      have : b ∈ P.filter (fun b => π x ≤ π (G.tail b)) := by
        simp [hb, hbx]
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hx)] at this
      simp at this
  | succ n ih =>
    intro x hx hxs
    by_cases hxt : x = t
    · subst hxt; exact ⟨[], rfl, by simp, by simp [verts]⟩
    obtain ⟨b, hb, hbx⟩ : ∃ b ∈ P, G.tail b = x := by
      rcases hxs with rfl | ⟨a, ha, rfl⟩
      · exact h.st
      · exact h.succ a ha hxt
    have hlt : π x < π (G.head b) := by rw [← hbx]; exact hπ b hb
    have hsub : P.filter (fun c => π (G.head b) ≤ π (G.tail c)) ⊂
        P.filter (fun c => π x ≤ π (G.tail c)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, by simp [hb, hbx], ?_⟩
        simp only [Finset.mem_filter, not_and, not_le]
        intro _; rw [hbx]; exact hlt
      · intro c; simp only [Finset.mem_filter]
        rintro ⟨hc, hc'⟩; exact ⟨hc, by omega⟩
    have hcard := Finset.card_lt_card hsub
    obtain ⟨l, hw, hlP, hlv⟩ := ih (G.head b) (by omega) (Or.inr ⟨b, hb, rfl⟩)
    refine ⟨b :: l, ⟨hbx, hw⟩, ?_, ?_⟩
    · intro c hc; rcases List.mem_cons.1 hc with rfl | hc
      · exact hb
      · exact hlP c hc
    · intro v hv
      simp only [verts, List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp
      · have : v ∈ verts G (G.head b) l := by
          simp only [verts, List.mem_cons]; exact hv
        have := (hlv v this).1
        constructor <;> intros <;> omega

lemma isPath_of_loc {s t : V} {P : Finset E} (h : Loc G s t P) : G.IsPath s t P := by
  obtain ⟨π, hπ⟩ := h.pot
  obtain ⟨l, hw, hlP, hlv⟩ := walk_to_t G h π hπ _ s le_rfl (Or.inl rfl)
  have hnd : (verts G s l).Nodup := by
    -- strictly increasing potential along the walk
    have key : ∀ (x : V) (l : List E), IsWalk G x t l → (∀ b ∈ l, b ∈ P) →
        (verts G x l).Nodup := by
      intro x l
      induction l generalizing x with
      | nil => intro _ _; simp [verts]
      | cons b l ih =>
        intro hw hP
        rw [isWalk_cons] at hw
        have ih' := ih (G.head b) hw.2 (fun c hc => hP c (List.mem_cons_of_mem _ hc))
        have hge : ∀ v ∈ verts G (G.head b) l, π (G.head b) ≤ π v := by
          -- potential increases along the walk inside `P`
          have aux : ∀ (y : V) (l : List E), IsWalk G y t l → (∀ c ∈ l, c ∈ P) →
              ∀ v ∈ verts G y l, π y ≤ π v := by
            intro y l
            induction l generalizing y with
            | nil => intro _ _ v hv; simp [verts] at hv; rw [hv]
            | cons c l ih2 =>
              intro hw2 hP2 v hv
              rw [isWalk_cons] at hw2
              simp only [verts, List.map_cons, List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact le_rfl
              · have h1 := ih2 (G.head c) hw2.2 (fun d hd => hP2 d (List.mem_cons_of_mem _ hd)) v
                  (by simp only [verts, List.mem_cons]; exact hv)
                have h2 := hπ c (hP2 c (by simp))
                rw [hw2.1] at h2
                omega
          exact aux _ l hw.2 (fun c hc => hP c (List.mem_cons_of_mem _ hc))
        have hlt : π x < π (G.head b) := by rw [← hw.1]; exact hπ b (hP b (by simp))
        show (x :: verts G (G.head b) l).Nodup
        rw [List.nodup_cons]
        refine ⟨fun hx => ?_, ih'⟩
        have := hge x hx; omega
    exact key s l hw hlP
  have hPl : P = l.toFinset := by
    apply le_antisymm
    · by_contra hne
      have hex : (P.filter (fun a => a ∉ l)).Nonempty := by
        rw [Finset.not_subset] at hne
        obtain ⟨a, ha, hal⟩ := hne
        exact ⟨a, by simp [ha, List.mem_toFinset.not.1 hal]⟩
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
      simp only [Finset.mem_filter] at ha hmin
      by_cases has : G.tail a = s
      · obtain ⟨c, l', rfl⟩ : ∃ c l', l = c :: l' := by
          cases l with
          | nil => exact absurd hw h.ne
          | cons c l' => exact ⟨c, l', rfl⟩
        have hc := hw.1
        have : a = c := h.ut a ha.1 c (hlP c (by simp)) (by rw [has, hc])
        exact ha.2 (by rw [this]; simp)
      · obtain ⟨b, hb, hbh⟩ := h.pred a ha.1 has
        have hbl : b ∈ l := by
          by_contra hbl
          have := hmin b ⟨hb, hbl⟩
          have h2 := hπ b hb
          rw [hbh] at h2; omega
        have hbt : G.head b ≠ t := by rw [hbh]; exact h.nt a ha.1
        obtain ⟨c, hc, hct⟩ := succ_arc G hw hbl hbt
        have : c = a := h.ut c (hlP c hc) a ha.1 (by rw [hct, hbh])
        exact ha.2 (this ▸ hc)
    · intro c hc; exact hlP c (List.mem_toFinset.1 hc)
  rw [hPl]
  exact isPath_of_walk G hw hnd

theorem isPath_iff_loc {s t : V} {P : Finset E} (hst : s ≠ t) :
    G.IsPath s t P ↔ Loc G s t P :=
  ⟨loc_of_isPath G hst, isPath_of_loc G⟩

/-- Two `s`-`t`-paths, one inside the other, are equal. -/
lemma loc_sub_eq {s t : V} {P Q : Finset E} (hQ : Loc G s t Q) (hP : Loc G s t P)
    (hsub : Q ⊆ P) : Q = P := by
  apply le_antisymm hsub
  obtain ⟨π, hπ⟩ := hP.pot
  by_contra hne
  have hex : (P.filter (fun a => a ∉ Q)).Nonempty := by
    rw [Finset.not_subset] at hne
    obtain ⟨a, ha, haQ⟩ := hne
    exact ⟨a, by simp [ha, haQ]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
  simp only [Finset.mem_filter] at ha hmin
  by_cases has : G.tail a = s
  · obtain ⟨c, hc, hcs⟩ := hQ.st
    have : c = a := hP.ut c (hsub hc) a ha.1 (by rw [hcs, has])
    exact ha.2 (this ▸ hc)
  · obtain ⟨b, hb, hbh⟩ := hP.pred a ha.1 has
    have hbQ : b ∈ Q := by
      by_contra hbQ
      have := hmin b ⟨hb, hbQ⟩
      have h2 := hπ b hb
      rw [hbh] at h2; omega
    have hbt : G.head b ≠ t := by rw [hbh]; exact hP.nt a ha.1
    obtain ⟨c, hc, hct⟩ := hQ.succ b hbQ hbt
    have : c = a := hP.ut c (hsub hc) a ha.1 (by rw [hct, hbh])
    exact ha.2 (this ▸ hc)

lemma path_sub_eq {s t : V} {P Q : Finset E} (hst : s ≠ t) (hQ : G.IsPath s t Q)
    (hP : G.IsPath s t P) (hsub : Q ⊆ P) : Q = P :=
  loc_sub_eq G (loc_of_isPath G hst hQ) (loc_of_isPath G hst hP) hsub


lemma Loc.en {s t : V} {P : Finset E} (h : Loc G s t P) : ∃ a ∈ P, G.head a = t := by
  obtain ⟨π, hπ⟩ := h.pot
  obtain ⟨e0, he0, _⟩ := h.st
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image P (fun e => π (G.head e)) ⟨e0, he0⟩
  refine ⟨e, he, ?_⟩
  by_contra hne
  obtain ⟨f, hf, hft⟩ := h.succ e he hne
  have h1 := hmax f hf
  have h2 := hπ f hf
  rw [hft] at h2; omega

/-- A successor-closed subset of a path starting at `s` is the whole path. -/
lemma eq_of_closed {s t : V} {P N : Finset E} (hP : Loc G s t P) (hNP : N ⊆ P)
    (hst : ∃ x ∈ N, G.tail x = s) (hsucc : ∀ x ∈ N, G.head x ≠ t → ∃ y ∈ N, G.tail y = G.head x) :
    N = P := by
  apply le_antisymm hNP
  obtain ⟨π, hπ⟩ := hP.pot
  by_contra hne
  have hex : (P.filter (fun a => a ∉ N)).Nonempty := by
    rw [Finset.not_subset] at hne
    obtain ⟨a, ha, haN⟩ := hne
    exact ⟨a, by simp [ha, haN]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a => π (G.tail a)) hex
  simp only [Finset.mem_filter] at ha hmin
  by_cases has : G.tail a = s
  · obtain ⟨c, hc, hcs⟩ := hst
    have : c = a := hP.ut c (hNP hc) a ha.1 (by rw [hcs, has])
    exact ha.2 (this ▸ hc)
  · obtain ⟨b, hb, hbh⟩ := hP.pred a ha.1 has
    have hbN : b ∈ N := by
      by_contra hbN
      have := hmin b ⟨hb, hbN⟩
      have h2 := hπ b hb
      rw [hbh] at h2; omega
    have hbt : G.head b ≠ t := by rw [hbh]; exact hP.nt a ha.1
    obtain ⟨c, hc, hct⟩ := hsucc b hbN hbt
    have : c = a := hP.ut c (hNP hc) a ha.1 (by rw [hct, hbh])
    exact ha.2 (this ▸ hc)

/-- A digraph with a strictly increasing potential is a DAG. -/
lemma isDAG_of_pot (π : V → ℕ) (hπ : ∀ a, π (G.tail a) < π (G.head a)) : G.IsDAG := by
  rintro C ⟨m, v, a, _, ha, _⟩
  have key : ∀ k : ℕ, (hk : k ≤ m) → π (v 0) + k ≤ π (v ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hπ (a ⟨k, by omega⟩)
      rw [(ha ⟨k, by omega⟩).1, (ha ⟨k, by omega⟩).2] at h2
      have : (⟨k, by omega⟩ : Fin (m + 1)) + 1 = ⟨k + 1, by omega⟩ := by
        ext; simp [Fin.val_add]; omega
      rw [this] at h2
      omega
  have h1 := key m le_rfl
  have h2 := hπ (a (Fin.last m))
  rw [(ha _).1, (ha _).2] at h2
  have : Fin.last m + 1 = 0 := by ext; simp [Fin.val_add]
  rw [this] at h2
  have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [this] at h1
  omega

end loc

section iso

variable {V₁ E₁ V₂ E₂ : Type} [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : Digraph V₁ E₁) (G₂ : Digraph V₂ E₂) (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂)
  (ht : ∀ x, G₂.tail (ψ x) = φ (G₁.tail x)) (hh : ∀ x, G₂.head (ψ x) = φ (G₁.head x))
include ht hh

lemma isPath_iso {u w : V₁} {P : Finset E₁} :
    G₂.IsPath (φ u) (φ w) (P.map ψ.toEmbedding) ↔ G₁.IsPath u w P := by
  constructor
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, hP⟩
    refine ⟨m, fun i => φ.symm (v i), fun i => ψ.symm (a i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact hinj (φ.symm.injective hij)
    · simp [hv0]
    · simp [hvl]
    · intro i
      have h1 := ht (ψ.symm (a i)); have h2 := hh (ψ.symm (a i))
      simp only [Equiv.apply_symm_apply] at h1 h2
      refine ⟨?_, ?_⟩
      · apply φ.injective; rw [← h1, (ha i).1]; simp
      · apply φ.injective; rw [← h2, (ha i).2]; simp
    · ext e
      have := congrArg (fun F => ψ e ∈ F) hP
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image,
        Finset.mem_univ, true_and, eq_iff_iff] at this
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [this]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  · rintro ⟨m, v, a, hinj, hv0, hvl, ha, rfl⟩
    refine ⟨m, fun i => φ (v i), fun i => ψ (a i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; exact hinj (φ.injective hij)
    · simp [hv0]
    · simp [hvl]
    · intro i; rw [ht, hh]; exact ⟨by rw [(ha i).1], by rw [(ha i).2]⟩
    · ext e; simp [Finset.mem_map_equiv]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩

lemma isPath_iso' {u w : V₁} {P : Finset E₂} :
    G₂.IsPath (φ u) (φ w) P ↔ G₁.IsPath u w (P.map ψ.symm.toEmbedding) := by
  rw [← isPath_iso G₁ G₂ φ ψ ht hh]
  congr!
  ext e; simp [Finset.mem_map_equiv]

lemma ident_iso (s t : V₁) (S : Finset E₁) :
    Ident G₂ (φ s) (φ t) (S.map ψ.toEmbedding) ↔ Ident G₁ s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map ψ.toEmbedding) (Q.map ψ.toEmbedding)
      ((isPath_iso G₁ G₂ φ ψ ht hh).2 hP) ((isPath_iso G₁ G₂ φ ψ ht hh).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    rw [isPath_iso' G₁ G₂ φ ψ ht hh] at hP hQ
    obtain ⟨e, he, hx⟩ := h _ _ hP hQ (fun h' => hne (by
      have := congrArg (fun F => F.map ψ.toEmbedding) h'
      simpa [Finset.map_map] using this))
    refine ⟨ψ e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

end iso

end ICT

end

-- ===== Solutions/ICC2a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.ThreeCopies

/-! # Theorem C.2: three copies of `D` (structured version) -/

namespace IC2

section construction

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V)

/-- the two copies `P_c ∪ P_2` of a path -/
def cp (c : Fin 3) (P : Finset E) : Finset (Fin 3 × E) :=
  Finset.univ.filter (fun x => (x.1 = c ∨ x.1 = 2) ∧ x.2 ∈ P)

lemma mem_cp {c : Fin 3} {P : Finset E} {x : Fin 3 × E} : x ∈ cp c P ↔ (x.1 = c ∨ x.1 = 2) ∧ x.2 ∈ P := by
  simp [cp]

lemma mem_L2 {allE : List E} (hall : ∀ e, e ∈ allE) {L : List (E × E)} {x y : Fin 3 × E} :
    (x, y) ∈ L2 D allE L ↔ (x.1 = 2 ∧ y.1 = 2 ∧ (x.2, y.2) ∈ L) ∨
      ((x.1 = 0 ∨ x.1 = 1) ∧ y.1 = 2 ∧ x.2 ≠ y.2 ∧ D.tail x.2 = D.tail y.2) := by
  obtain ⟨xc, xe⟩ := x; obtain ⟨yc, ye⟩ := y
  simp only [L2, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨p, hp, ⟨h1, h2⟩, h3, h4⟩ | ⟨p, ⟨⟨e, -, e', -, rfl⟩, hne, ht⟩, h⟩)
    · subst h1 h3 h2 h4; exact Or.inl ⟨rfl, rfl, hp⟩
    · rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
      · subst h1 h2 h3 h4; exact Or.inr ⟨Or.inl rfl, rfl, hne, ht⟩
      · subst h1 h2 h3 h4; exact Or.inr ⟨Or.inr rfl, rfl, hne, ht⟩
  · rintro (⟨h1, h2, h⟩ | ⟨hc, h2, hne, ht⟩)
    · subst h1 h2; exact Or.inl ⟨_, h, ⟨rfl, rfl⟩, rfl, rfl⟩
    · subst h2
      refine Or.inr ⟨(xe, ye), ⟨⟨xe, hall _, ye, hall _, rfl⟩, hne, ht⟩, ?_⟩
      rcases hc with rfl | rfl
      · exact Or.inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · exact Or.inr ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end construction

end IC2

end

-- ===== Solutions/ICC2b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.ThreeCopies

namespace IC2

section walk
variable {V E : Type} [DecidableEq E] {G : Digraph V E}

/-- walking backwards along a locally characterized path -/
lemma walk_back {s t : V} {P : Finset E} (h : ICT.Loc G s t P) (Q R : E → Prop)
    (hR : ∀ x ∈ P, Q x → G.tail x = s → R x)
    (hstep : ∀ x ∈ P, Q x → ¬ R x → ∀ y ∈ P, G.head y = G.tail x → Q y)
    (a : E) (ha : a ∈ P) (hQa : Q a) : ∃ y ∈ P, Q y ∧ R y := by
  obtain ⟨π, hπ⟩ := h.pot
  suffices H : ∀ n, ∀ x ∈ P, π (G.tail x) ≤ n → Q x → ∃ y ∈ P, Q y ∧ R y from
    H _ a ha le_rfl hQa
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn hQx
    by_cases hRx : R x
    · exact ⟨x, hx, hQx, hRx⟩
    · have hs : G.tail x ≠ s := fun h' => hRx (hR x hx hQx h')
      obtain ⟨y, hy, hyx⟩ := h.pred x hx hs
      have := hπ y hy
      rw [hyx] at this
      exact ih _ (lt_of_lt_of_le this hn) y hy le_rfl (hstep x hx hQx hRx y hy hyx)
end walk

section main

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V)

lemma nu_two (v : V) : nu s t 2 v = (2, v) := by simp [nu]

lemma nu_zero (v : V) : nu s t 0 v = if v = t then (2, s) else (0, v) := by simp [nu]

lemma nu_one (v : V) : nu s t 1 v = if v = s then (0, s) else if v = t then (2, s) else (1, v) := by
  simp [nu]

lemma nu_s (hst : s ≠ t) {c : Fin 3} (hc : c ≠ 2) : nu s t c s = (0, s) := by
  fin_cases c
  · simp [nu_zero, hst]
  · simp [nu_one]
  · exact absurd rfl hc

lemma nu_t (hst : s ≠ t) {c : Fin 3} (hc : c ≠ 2) : nu s t c t = (2, s) := by
  fin_cases c
  · simp [nu_zero]
  · simp [nu_one, Ne.symm hst]
  · exact absurd rfl hc

/-- off `t`, copies `0,1` stay out of copy 2 -/
lemma nu_fst {c : Fin 3} (hc : c ≠ 2) {v : V} (hv : v ≠ t) : (nu s t c v).1 ≠ 2 := by
  fin_cases c
  · simp [nu_zero, hv]
  · by_cases h : v = s
    · simp [nu_one, h]
    · simp [nu_one, h, hv]
  · exact absurd rfl hc

lemma nu_snd {c : Fin 3} (hc : c ≠ 2) {v : V} (hv : v ≠ t) : (nu s t c v).2 = v := by
  fin_cases c
  · simp [nu_zero, hv]
  · by_cases h : v = s
    · simp [nu_one, h]
    · simp [nu_one, h, hv]
  · exact absurd rfl hc

lemma nu_copy {c : Fin 3} (hc : c ≠ 2) {v : V} (hv : v ≠ t) (hvs : v ≠ s) : nu s t c v = (c, v) := by
  fin_cases c
  · simp [nu_zero, hv]
  · simp [nu_one, hv, hvs]
  · exact absurd rfl hc

lemma nu_inj (hst : s ≠ t) (c : Fin 3) {v w : V} (h : nu s t c v = nu s t c w) : v = w := by
  fin_cases c
  · simp only [Fin.zero_eta, nu_zero] at h
    split_ifs at h with h1 h2 h2 <;> simp_all
  · simp only [Fin.mk_one, nu_one] at h
    split_ifs at h with h1 h2 h3 h3 h4 h3 h4 <;> simp_all
  · simpa [nu_two] using h

/-- if a copy-`0/1` node lies in copy 2 then it is the image of `t` -/
lemma nu_eq_two (hst : s ≠ t) {c : Fin 3} (hc : c ≠ 2) {v w : V} (h : nu s t c v = (2, w)) : v = t ∧ w = s := by
  by_cases hv : v = t
  · subst hv; rw [nu_t s v hst hc] at h; simp at h; exact ⟨rfl, h.symm⟩
  · exact absurd (congrArg Prod.fst h) (nu_fst s t hc hv)

variable (allE : List E) (L : List (E × E))

/-- potential for the three-copy graph -/
def pv (π : V → ℕ) (M : ℕ) (x : Fin 3 × V) : ℕ := if x.1 = 2 then π x.2 + M else π x.2

lemma pv_ne (π : V → ℕ) (M : ℕ) (x : Fin 3 × V) (h : x.1 ≠ 2) : pv π M x = π x.2 := by
  simp [pv, h]

lemma pv_two (π : V → ℕ) (M : ℕ) (v : V) : pv π M (2, v) = π v + M := by simp [pv]

local notation "D'" => D2 D s t
local notation "F'" => FpL (L2 D allE L)

lemma D2_tail (x : Fin 3 × E) : (D2 D s t).tail x = nu s t x.1 (D.tail x.2) := rfl
lemma D2_head (x : Fin 3 × E) : (D2 D s t).head x = nu s t x.1 (D.head x.2) := rfl

variable (hst : s ≠ t) (hnt : ∀ e, D.tail e ≠ t) (hnh : ∀ e, D.head e ≠ s)
include hst hnt hnh

lemma cp_loc {c : Fin 3} (hc : c ≠ 2) {P : Finset E} (hP : ICT.Loc D s t P) :
    ICT.Loc (D2 D s t) (0, s) (2, t) (cp c P) := by
  have h2c : (2 : Fin 3) ≠ c := Ne.symm hc
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a1, a⟩ ha ⟨b1, b⟩ hb h
    rw [mem_cp] at ha hb
    simp only [D2_tail] at h ⊢
    obtain ⟨ha1, ha⟩ := ha; obtain ⟨hb1, hb⟩ := hb
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · rw [hP.ut a ha b hb (nu_inj s t hst _ h)]
    · rw [nu_two] at h; exact absurd (congrArg Prod.fst h) (nu_fst s t hc (hnt a))
    · rw [nu_two] at h; exact absurd (congrArg Prod.fst h).symm (nu_fst s t hc (hnt b))
    · rw [hP.ut a ha b hb (nu_inj s t hst _ h)]
  · rintro ⟨a1, a⟩ ha ⟨b1, b⟩ hb h
    rw [mem_cp] at ha hb
    simp only [D2_head] at h ⊢
    obtain ⟨ha1, ha⟩ := ha; obtain ⟨hb1, hb⟩ := hb
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · rw [hP.uh a ha b hb (nu_inj s t hst _ h)]
    · rw [nu_two] at h; exact absurd (nu_eq_two s t hst hc h).2 (hnh b)
    · rw [nu_two] at h; exact absurd (nu_eq_two s t hst hc h.symm).2 (hnh a)
    · rw [hP.uh a ha b hb (nu_inj s t hst _ h)]
  · obtain ⟨a, ha, has⟩ := hP.st
    exact ⟨(c, a), mem_cp.2 ⟨Or.inl rfl, ha⟩, by rw [D2_tail]; simp only; rw [has, nu_s s t hst hc]⟩
  · rintro ⟨a1, a⟩ ha h
    rw [mem_cp] at ha; rw [D2_head] at h
    obtain ⟨ha1, ha⟩ := ha
    rcases ha1 with rfl | rfl
    · by_cases hat : D.head a = t
      · simp only at h; rw [hat, nu_t s t hst hc] at h; simp at h
      · have := nu_snd s t hc hat
        have h2 := congrArg Prod.snd h
        simp only at h2 this
        exact hnh a (this ▸ h2)
    · simp only [nu_two] at h; simp at h
  · rintro ⟨a1, a⟩ ha h
    rw [mem_cp] at ha; rw [D2_tail] at h
    obtain ⟨ha1, ha⟩ := ha
    rcases ha1 with rfl | rfl
    · exact nu_fst s t hc (hnt a) (by simp only at h; rw [h])
    · simp only [nu_two] at h; simp only [Prod.mk.injEq, true_and] at h; exact hnt a h
  · rintro ⟨a1, a⟩ ha h
    rw [mem_cp] at ha; simp only [D2_head, D2_tail] at h ⊢
    obtain ⟨ha1, ha⟩ := ha
    rcases ha1 with rfl | rfl
    · by_cases hat : D.head a = t
      · obtain ⟨b, hb, hbs⟩ := hP.st
        exact ⟨(2, b), mem_cp.2 ⟨Or.inr rfl, hb⟩, by simp only; rw [hbs, nu_two, hat, nu_t s t hst hc]⟩
      · obtain ⟨b, hb, hba⟩ := hP.succ a ha hat
        exact ⟨(a1, b), mem_cp.2 ⟨Or.inl rfl, hb⟩, by simp only; rw [hba]⟩
    · have hat : D.head a ≠ t := by intro h'; apply h; rw [nu_two, h']
      obtain ⟨b, hb, hba⟩ := hP.succ a ha hat
      exact ⟨(2, b), mem_cp.2 ⟨Or.inr rfl, hb⟩, by simp only; rw [hba]⟩
  · rintro ⟨a1, a⟩ ha h
    rw [mem_cp] at ha; simp only [D2_head, D2_tail] at h ⊢
    obtain ⟨ha1, ha⟩ := ha
    rcases ha1 with rfl | rfl
    · have has : D.tail a ≠ s := by intro h'; apply h; rw [h', nu_s s t hst hc]
      obtain ⟨b, hb, hba⟩ := hP.pred a ha has
      exact ⟨(a1, b), mem_cp.2 ⟨Or.inl rfl, hb⟩, by simp only; rw [hba]⟩
    · by_cases has : D.tail a = s
      · obtain ⟨b, hb, hbt⟩ := hP.en
        exact ⟨(c, b), mem_cp.2 ⟨Or.inl rfl, hb⟩, by simp only; rw [hbt, nu_t s t hst hc, nu_two, has]⟩
      · obtain ⟨b, hb, hba⟩ := hP.pred a ha has
        exact ⟨(2, b), mem_cp.2 ⟨Or.inr rfl, hb⟩, by simp only; rw [hba]⟩
  · obtain ⟨π, hπ⟩ := hP.pot
    let M := Finset.univ.sup π + 1
    refine ⟨pv π M, ?_⟩
    rintro ⟨a1, a⟩ ha
    rw [mem_cp] at ha
    obtain ⟨ha1, ha⟩ := ha
    simp only [D2_tail, D2_head] at ha1 ha ⊢
    have hπa := hπ a ha
    rcases ha1 with rfl | rfl
    · have h1 := nu_fst s t hc (hnt a)
      have h2 := nu_snd s t hc (hnt a)
      rw [pv_ne _ _ _ h1, h2]
      by_cases hat : D.head a = t
      · rw [hat, nu_t s t hst hc, pv_two]
        have : π (D.tail a) ≤ Finset.univ.sup π := Finset.le_sup (Finset.mem_univ _)
        omega
      · rw [pv_ne _ _ _ (nu_fst s t hc hat), nu_snd s t hc hat]
        exact hπa
    · rw [nu_two, nu_two, pv_two, pv_two]; omega

end main

end IC2

end

-- ===== Solutions/ICC2c.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.ThreeCopies

namespace IC2

section main

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) (allE : List E) (L : List (E × E))

/-- arcs of copy `c` used by `P'` -/
def Mc (c : Fin 3) (P' : Finset (Fin 3 × E)) : Finset E := Finset.univ.filter (fun e => (c, e) ∈ P')

lemma mem_Mc {c : Fin 3} {P' : Finset (Fin 3 × E)} {e : E} : e ∈ Mc c P' ↔ (c, e) ∈ P' := by
  simp [Mc]

lemma fin3_cases {c : Fin 3} (hc : c ≠ 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp_all

lemma forb {P' : Finset (Fin 3 × E)} (hv : ∀ f ∈ FpL (L2 D allE L), ¬ f ⊆ P')
    {x y : Fin 3 × E} (hxy : (x, y) ∈ L2 D allE L) (hx : x ∈ P') (hy : y ∈ P') : False := by
  apply hv {x, y} ⟨(x, y), hxy, rfl⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

lemma forb2 (hall : ∀ e, e ∈ allE) {P' : Finset (Fin 3 × E)} (hv : ∀ f ∈ FpL (L2 D allE L), ¬ f ⊆ P')
    {c : Fin 3} (hc : c ≠ 2) {e e' : E} (hne : e ≠ e') (ht : D.tail e = D.tail e')
    (hx : (c, e) ∈ P') (hy : (2, e') ∈ P') : False :=
  forb D allE L hv ((mem_L2 D hall).2 (Or.inr ⟨fin3_cases hc, rfl, hne, ht⟩)) hx hy

variable (hst : s ≠ t) (hnt : ∀ e, D.tail e ≠ t) (hnh : ∀ e, D.head e ≠ s)
include hst hnt hnh

lemma cp_valid (hall : ∀ e, e ∈ allE) {c : Fin 3} (hc : c ≠ 2) {P : Finset E}
    (hP : D.IsValidPath s t (FpL L) P) :
    (D2 D s t).IsValidPath (0, s) (2, t) (FpL (L2 D allE L)) (cp c P) := by
  have hL := (ICT.isPath_iff_loc D hst).1 hP.1
  refine ⟨(ICT.isPath_iff_loc (D2 D s t) (by simp)).2 (cp_loc D s t hst hnt hnh hc hL), ?_⟩
  rintro f ⟨⟨x, y⟩, hxy, rfl⟩ hsub
  have hx : x ∈ cp c P := hsub (by simp)
  have hy : y ∈ cp c P := hsub (by simp)
  rw [mem_cp] at hx hy
  rcases (mem_L2 D hall).1 hxy with ⟨h1, h2, h⟩ | ⟨h1, h2, hne, ht⟩
  · apply hP.2 {x.2, y.2} ⟨_, h, rfl⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx.2
    · exact hy.2
  · exact hne (hL.ut _ hx.2 _ hy.2 ht)

/-- the copy-2 part of a valid path of `D'` is a valid path of `D` -/
lemma two_loc (hall : ∀ e, e ∈ allE) {P' : Finset (Fin 3 × E)}
    (hP' : ICT.Loc (D2 D s t) (0, s) (2, t) P') (hv : ∀ f ∈ FpL (L2 D allE L), ¬ f ⊆ P') :
    ICT.Loc D s t (Mc 2 P') ∧ ∀ f ∈ FpL L, ¬ f ⊆ Mc 2 P' := by
  refine ⟨⟨hst, ?_, ?_, ?_, fun a _ => hnh a, fun a _ => hnt a, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb h
    rw [mem_Mc] at ha hb
    have := hP'.ut _ ha _ hb (by simp only [D2_tail, nu_two]; rw [h])
    simpa using this
  · intro a ha b hb h
    rw [mem_Mc] at ha hb
    have := hP'.uh _ ha _ hb (by simp only [D2_head, nu_two]; rw [h])
    simpa using this
  · -- walk back from the last arc, which lies in copy 2
    obtain ⟨⟨c, a⟩, ha, hat⟩ := hP'.en
    simp only [D2_head] at hat
    have hc : c = 2 := by
      by_contra hc
      have := nu_eq_two s t hst hc hat
      exact hst this.2.symm
    subst hc
    obtain ⟨y, hy, hy2, hys⟩ := walk_back hP' (fun x => x.1 = 2) (fun x => (D2 D s t).tail x = (2, s))
      (by
        rintro ⟨c, x⟩ _ hc h
        simp only [D2_tail] at h hc
        subst hc; simp [nu_two] at h)
      (by
        rintro ⟨c, x⟩ _ hc hR ⟨c', y⟩ _ hyx
        simp only [D2_tail, D2_head] at hc hR hyx ⊢
        subst hc
        by_contra hc'
        have := nu_eq_two s t hst hc' (hyx.trans (nu_two s t _))
        apply hR; rw [nu_two, ← this.2])
      _ ha rfl
    obtain ⟨c, y⟩ := y
    simp only [D2_tail] at hy2 hys
    subst hy2
    rw [nu_two] at hys
    exact ⟨y, mem_Mc.2 hy, by simpa using hys⟩
  · intro a ha hat
    rw [mem_Mc] at ha
    obtain ⟨⟨c, b⟩, hb, hba⟩ := hP'.succ _ ha (by simp only [D2_head, nu_two]; simpa using hat)
    simp only [D2_tail, D2_head, nu_two] at hba
    by_cases hc : c = 2
    · subst hc; rw [nu_two] at hba
      exact ⟨b, mem_Mc.2 hb, by simpa using hba⟩
    · exact absurd (nu_eq_two s t hst hc hba).1 (hnt b)
  · intro a ha has
    rw [mem_Mc] at ha
    obtain ⟨⟨c, b⟩, hb, hba⟩ := hP'.pred _ ha (by simp [D2_tail, nu_two])
    simp only [D2_tail, D2_head, nu_two] at hba
    by_cases hc : c = 2
    · subst hc; rw [nu_two] at hba
      exact ⟨b, mem_Mc.2 hb, by simpa using hba⟩
    · have := (nu_eq_two s t hst hc hba).2; exact (has (by rw [this])).elim
  · obtain ⟨π, hπ⟩ := hP'.pot
    refine ⟨fun v => π (2, v), fun a ha => ?_⟩
    have := hπ _ (mem_Mc.1 ha)
    simpa [D2_tail, D2_head, nu_two] using this
  · rintro f ⟨⟨e, e'⟩, h, rfl⟩ hsub
    have he : e ∈ Mc 2 P' := hsub (by simp)
    have he' : e' ∈ Mc 2 P' := hsub (by simp)
    exact forb D allE L hv ((mem_L2 D hall).2 (Or.inl ⟨rfl, rfl, h⟩)) (mem_Mc.1 he) (mem_Mc.1 he')

lemma succ_copy {c c' : Fin 3} (hc : c ≠ 2) {y : E} {w : V} (hws : w ≠ s)
    (h : nu s t c' (D.tail y) = (c, w)) : c' = c ∧ D.tail y = w := by
  by_cases h2 : c' = 2
  · subst h2; rw [nu_two] at h; simp at h; exact absurd h.1.symm hc
  · have hyt := hnt y
    by_cases hys : D.tail y = s
    · rw [hys, nu_s s t hst h2] at h
      simp at h; exact absurd h.2.symm hws
    · rw [nu_copy s t h2 hyt hys] at h; simpa using h

/-- Claim C.3 (converse part) -/
theorem claimC3 (hall : ∀ e, e ∈ allE) {P' : Finset (Fin 3 × E)}
    (hP' : (D2 D s t).IsValidPath (0, s) (2, t) (FpL (L2 D allE L)) P') :
    ∃ c : Fin 3, c ≠ 2 ∧ D.IsValidPath s t (FpL L) (Mc 2 P') ∧ P' = cp c (Mc 2 P') := by
  have hL' := (ICT.isPath_iff_loc (D2 D s t) (by simp)).1 hP'.1
  obtain ⟨hL, hv⟩ := two_loc D s t allE L hst hnt hnh hall hL' hP'.2
  set P := Mc 2 P'
  obtain ⟨⟨c, e0⟩, he0, he0s⟩ := hL'.st
  simp only [D2_tail] at he0s
  have hc : c ≠ 2 := by rintro rfl; simp [nu_two] at he0s
  have he0s' : D.tail e0 = s := by
    by_contra h
    by_cases h' : D.tail e0 = t
    · exact hnt _ h'
    · rw [nu_copy s t hc h' h] at he0s; simp at he0s; exact h he0s.2
  refine ⟨c, hc, ⟨(ICT.isPath_iff_loc D hst).2 hL, hv⟩, ?_⟩
  -- every arc of `P` is used in copy `c`
  have hPM : P ⊆ Mc c P' := by
    have : Mc c P' ∩ P = P := by
      refine ICT.eq_of_closed D hL Finset.inter_subset_right ?_ ?_
      · obtain ⟨e1, he1, he1s⟩ := hL.st
        have : e0 = e1 := by
          by_contra hne
          exact forb2 D allE L hall hP'.2 hc hne (he0s'.trans he1s.symm) he0 (mem_Mc.1 he1)
        subst this
        exact ⟨e0, Finset.mem_inter.2 ⟨mem_Mc.2 he0, he1⟩, he0s'⟩
      · intro x hx hxt
        rw [Finset.mem_inter, mem_Mc] at hx
        have hxs := hnh x
        obtain ⟨⟨c', y⟩, hy, hyx⟩ := hL'.succ _ hx.1 (by
          simp only [D2_head]; rw [nu_copy s t hc hxt hxs]; simp [hc])
        simp only [D2_tail, D2_head] at hyx
        rw [nu_copy s t hc hxt hxs] at hyx
        obtain ⟨rfl, hyx'⟩ := succ_copy D s t hst hnt hnh hc hxs hyx
        obtain ⟨z, hz, hzx⟩ := hL.succ x hx.2 hxt
        have : y = z := by
          by_contra hne
          exact forb2 D allE L hall hP'.2 hc hne (hyx'.trans hzx.symm) hy (mem_Mc.1 hz)
        subst this
        exact ⟨y, Finset.mem_inter.2 ⟨mem_Mc.2 hy, hz⟩, hyx'⟩
    rw [← this]; exact Finset.inter_subset_left
  have hsub : cp c P ⊆ P' := by
    rintro ⟨c'', e⟩ he
    rw [mem_cp] at he
    obtain ⟨h1, h2⟩ := he
    simp only at h1 h2
    rcases h1 with rfl | rfl
    · exact mem_Mc.1 (hPM h2)
    · exact mem_Mc.1 h2
  exact (ICT.loc_sub_eq (D2 D s t) (cp_loc D s t hst hnt hnh hc hL) hL' hsub).symm

end main

end IC2

end

-- ===== Solutions/ICC2d.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.ThreeCopies

/-! # Theorem C.2: the identification equivalence -/

namespace IC2

section ident
variable {V E : Type} [DecidableEq E] (D : Digraph V E)

/-- identifying sets for valid paths, phrased with arc sets -/
def IdentV (s t : V) (F : Set (Finset E)) (T : Finset E) : Prop :=
  ∀ R R', D.IsValidPath s t F R → D.IsValidPath s t F R' → R ≠ R' → ∃ e ∈ T, ¬ (e ∈ R ↔ e ∈ R')

lemma identV_iff (s t : V) (F : Set (Finset E)) (T : Finset E) :
    IsIdentifying (D.XvalidPath s t F) T ↔ IdentV D s t F T := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e, he, hx⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ (fun h' => hne (IC411.indicator_inj h'))
    exact ⟨e, he, (IC411.indicator_ne_iff P Q e).1 hx⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h P Q hP hQ (fun h' => hne (by rw [h']))
    exact ⟨e, he, (IC411.indicator_ne_iff P Q e).2 hx⟩
end ident

section main

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (D : Digraph V E) (s t : V) (allE : List E) (L : List (E × E))

lemma mem_Eb2 {x : Fin 3 × E} : x ∈ (Eb2 : Finset (Fin 3 × E)) ↔ x.1 = 2 := by simp [Eb2]

variable (hst : s ≠ t) (hnt : ∀ e, D.tail e ≠ t) (hnh : ∀ e, D.head e ≠ s)
include hst hnt hnh

/-- Theorem C.2, the equivalence of the reduction -/
theorem c2_iff (hall : ∀ e, e ∈ allE) (k : ℕ) :
    (∃ S' : Finset (Fin 3 × E), S'.card ≤ k ∧
      IsIdentifying ((D2 D s t).XvalidPath (0, s) (2, t) (FpL (L2 D allE L))) (S' ∪ Eb2)) ↔
    (∃ S : Finset E, S.card ≤ k ∧ ∀ P, D.IsValidPath s t (FpL L) P → ∃ e ∈ P, e ∈ S) := by
  constructor
  · rintro ⟨S', hk, hS'⟩
    rw [identV_iff] at hS'
    refine ⟨(S'.filter (fun x => x.1 ≠ 2)).image Prod.snd,
      (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hk, ?_⟩
    intro P hP
    have h0 := cp_valid D s t allE L hst hnt hnh hall (c := 0) (by decide) hP
    have h1 := cp_valid D s t allE L hst hnt hnh hall (c := 1) (by decide) hP
    have hL := (ICT.isPath_iff_loc D hst).1 hP.1
    obtain ⟨a, ha, -⟩ := hL.st
    have hne : cp 0 P ≠ cp 1 P := by
      intro h
      have : ((0 : Fin 3), a) ∈ cp 1 P := h ▸ (mem_cp.2 ⟨Or.inl rfl, ha⟩)
      rw [mem_cp] at this; simp at this
    obtain ⟨⟨c, e⟩, hx, hdiff⟩ := hS' _ _ h0 h1 hne
    simp only [mem_cp] at hdiff
    have hc : c ≠ 2 := by rintro rfl; simp at hdiff
    have hxS : (c, e) ∈ S' := by
      rcases Finset.mem_union.1 hx with h | h
      · exact h
      · exact absurd (mem_Eb2.1 h) hc
    have heP : e ∈ P := by by_contra h; simp [h] at hdiff
    exact ⟨e, heP, Finset.mem_image.2 ⟨(c, e), Finset.mem_filter.2 ⟨hxS, hc⟩, rfl⟩⟩
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.image (fun e => ((0 : Fin 3), e)), Finset.card_image_le.trans hk, ?_⟩
    rw [identV_iff]
    intro P' Q' hP' hQ' hne
    obtain ⟨c, hc, hP, hPe⟩ := claimC3 D s t allE L hst hnt hnh hall hP'
    obtain ⟨c', hc', hQ, hQe⟩ := claimC3 D s t allE L hst hnt hnh hall hQ'
    set P := Mc 2 P'
    set Q := Mc 2 Q'
    by_cases hPQ : P = Q
    · rw [hPe, hQe, ← hPQ] at hne ⊢
      have hcc : c ≠ c' := by rintro rfl; exact hne rfl
      obtain ⟨e, heP, heS⟩ := hS P hP
      refine ⟨((0 : Fin 3), e), Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, heS, rfl⟩), ?_⟩
      simp only [mem_cp, heP, and_true]
      rcases fin3_cases hc with rfl | rfl <;> rcases fin3_cases hc' with rfl | rfl <;> simp_all
    · obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ P ↔ e ∈ Q) := by
        by_contra h; push Not at h; exact hPQ (Finset.ext h)
      refine ⟨((2 : Fin 3), e), Finset.mem_union_right _ (mem_Eb2.2 rfl), ?_⟩
      rw [hPe, hQe]
      simpa [mem_cp] using he

/-- the restrictions of Theorem C.2: every arc lies on a valid path -/
theorem c2_restr (hall : ∀ e, e ∈ allE)
    (hcov : ∀ e, ∃ P, D.IsValidPath s t (FpL L) P ∧ e ∈ P) (x : Fin 3 × E) :
    ∃ P', (D2 D s t).IsValidPath (0, s) (2, t) (FpL (L2 D allE L)) P' ∧ x ∈ P' := by
  obtain ⟨c, e⟩ := x
  obtain ⟨P, hP, heP⟩ := hcov e
  by_cases hc : c = 2
  · subst hc
    exact ⟨cp 0 P, cp_valid D s t allE L hst hnt hnh hall (by decide) hP, mem_cp.2 ⟨Or.inr rfl, heP⟩⟩
  · exact ⟨cp c P, cp_valid D s t allE L hst hnt hnh hall hc hP, mem_cp.2 ⟨Or.inl rfl, heP⟩⟩

end main

/-- every pair of `D'` meets `Ē = E₂` in its second arc -/
lemma L2_snd {V E : Type} [DecidableEq V] [DecidableEq E] (D : Digraph V E) (allE : List E) (L : List (E × E))
    {x y : Fin 3 × E} (h : (x, y) ∈ L2 D allE L) : y.1 = 2 := by
  simp only [L2, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨p, -, h⟩ | ⟨p, -, h | h⟩ <;> simp [Prod.ext_iff] at h <;> simp [← h.2.1]

/-- Theorem C.2 (typed form) -/
theorem c2_main {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (s t : V) (allE : List E) (L : List (E × E)) (k : ℕ)
    (hst : s ≠ t) (hall : ∀ e, e ∈ allE)
    (hcov : ∀ e, ∃ P, D.IsValidPath s t (FpL L) P ∧ e ∈ P) :
    ((∃ S' : Finset (Fin 3 × E), S'.card ≤ k ∧
        IsIdentifying ((D2 D s t).XvalidPath (0, s) (2, t) (FpL (L2 D allE L))) (S' ∪ Eb2)) ↔
      (∃ S : Finset E, S.card ≤ k ∧ ∀ P, D.IsValidPath s t (FpL L) P → ∃ e ∈ P, e ∈ S)) ∧
    (∀ x, ∃ P', (D2 D s t).IsValidPath (0, s) (2, t) (FpL (L2 D allE L)) P' ∧ x ∈ P') ∧
    (∀ x y, (x, y) ∈ L2 D allE L → y ∈ (Eb2 : Finset (Fin 3 × E))) := by
  have hnt : ∀ e, D.tail e ≠ t := fun e => by
    obtain ⟨P, hP, he⟩ := hcov e
    exact ((ICT.isPath_iff_loc D hst).1 hP.1).nt e he
  have hnh : ∀ e, D.head e ≠ s := fun e => by
    obtain ⟨P, hP, he⟩ := hcov e
    exact ((ICT.isPath_iff_loc D hst).1 hP.1).nh e he
  exact ⟨c2_iff D s t allE L hst hnt hnh hall k, c2_restr D s t allE L hst hnt hnh hall hcov,
    fun x y h => mem_Eb2.2 (L2_snd D allE L h)⟩

end IC2

end


open IdentifyControl IdentifyControl.ThreeCopies in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (s t : V) (allE : List E) (L : List (E × E)) (k : ℕ)
    (hst : s ≠ t) (hall : ∀ e, e ∈ allE)
    (hcov : ∀ e, ∃ P, D.IsValidPath s t (FpL L) P ∧ e ∈ P) :
    ((∃ S' : Finset (Fin 3 × E), S'.card ≤ k ∧
        IsIdentifying ((D2 D s t).XvalidPath (0, s) (2, t) (FpL (L2 D allE L))) (S' ∪ Eb2)) ↔
      (∃ S : Finset E, S.card ≤ k ∧ ∀ P, D.IsValidPath s t (FpL L) P → ∃ e ∈ P, e ∈ S)) ∧
    (∀ x, ∃ P', (D2 D s t).IsValidPath (0, s) (2, t) (FpL (L2 D allE L)) P' ∧ x ∈ P') ∧
    (∀ x y, (x, y) ∈ L2 D allE L → y ∈ (Eb2 : Finset (Fin 3 × E))) :=
  IC2.c2_main D s t allE L k hst hall hcov
