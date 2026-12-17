-- Prove2me | solution 1 for IdentifyControl.bundle_gadget_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:10:06.691263+00:00
-- url     : https://prove2.me/submissions/4d432630-5a49-40f7-9821-ef73ee6e800f

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- ===== IC46A =====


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

-- ===== IC411A =====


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

-- ===== IC411B =====


open IdentifyControl

namespace IC411

open IC46

section lift

variable {I : CompletionInst}

/-- route `(u, u_j), (u_j, v)` (or the copied arc for `j ∉ Ē`) -/
def rA (j : Fin I.G.arcs.length) : List (Fin I.G.arcs.length × Fin 5) :=
  if j ∈ I.Ebar then [(j, 0), (j, 3)] else [(j, 0)]
/-- route `(u, u_j), (u_j, v_j), (v_j, v)` -/
def rB (j : Fin I.G.arcs.length) : List (Fin I.G.arcs.length × Fin 5) := [(j, 0), (j, 2), (j, 4)]
/-- route `(u, v_j), (v_j, v)` -/
def rC (j : Fin I.G.arcs.length) : List (Fin I.G.arcs.length × Fin 5) := [(j, 1), (j, 4)]

/-- the conditions a choice of routes must satisfy -/
structure Routes (ρ : Fin I.G.arcs.length → List (Fin I.G.arcs.length × Fin 5)) : Prop where
  fst : ∀ j, ∀ x ∈ ρ j, x.1 = j
  walk : ∀ j, IsWalk (H I) (gι I ((D I).tail j)) (gι I ((D I).head j)) (ρ j)
  nodup : ∀ j, ((ρ j).map (H I).head).Nodup
  heads : ∀ j, ∀ x ∈ (ρ j).map (H I).head, x = gU I j ∨ x = gW I j ∨ x = gι I ((D I).head j)

lemma routes_A : Routes (I := I) rA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x hx; by_cases hj : j ∈ I.Ebar <;> simp [rA, hj] at hx <;> rcases hx with rfl | rfl <;> rfl
  · intro j; by_cases hj : j ∈ I.Ebar
    · simp [rA, hj, H_tail_in, H_head_in]
    · simp [rA, hj, H_tail_out, H_head_out]
  · intro j; by_cases hj : j ∈ I.Ebar
    · simp [rA, hj, H_head_in]
    · simp [rA, hj, H_head_out]
  · intro j x hx; by_cases hj : j ∈ I.Ebar
    · simp [rA, hj, H_head_in] at hx; rcases hx with rfl | rfl <;> simp
    · simp [rA, hj, H_head_out] at hx; subst hx; simp

/-- replace the route of one gadget `j₀ ∈ Ē` -/
def rSwap (j₀ : Fin I.G.arcs.length) (r : Fin I.G.arcs.length → List (Fin I.G.arcs.length × Fin 5))
    (j : Fin I.G.arcs.length) : List (Fin I.G.arcs.length × Fin 5) :=
  if j = j₀ then r j else rA j

lemma routes_B {j₀ : Fin I.G.arcs.length} (hj₀ : j₀ ∈ I.Ebar) : Routes (I := I) (rSwap j₀ rB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x hx; by_cases h : j = j₀
    · subst h; simp [rSwap, rB] at hx; rcases hx with rfl | rfl | rfl <;> rfl
    · simp only [rSwap, h, if_false] at hx; exact routes_A.fst j x hx
  · intro j; by_cases h : j = j₀
    · subst h; simp [rSwap, rB, H_tail_in hj₀, H_head_in hj₀]
    · simp only [rSwap, h, if_false]; exact routes_A.walk j
  · intro j; by_cases h : j = j₀
    · subst h; simp [rSwap, rB, H_head_in hj₀]
    · simp only [rSwap, h, if_false]; exact routes_A.nodup j
  · intro j x hx; by_cases h : j = j₀
    · subst h; simp [rSwap, rB, H_head_in hj₀] at hx; rcases hx with rfl | rfl | rfl <;> simp
    · simp only [rSwap, h, if_false] at hx; exact routes_A.heads j x hx

lemma routes_C {j₀ : Fin I.G.arcs.length} (hj₀ : j₀ ∈ I.Ebar) : Routes (I := I) (rSwap j₀ rC) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x hx; by_cases h : j = j₀
    · subst h; simp [rSwap, rC] at hx; rcases hx with rfl | rfl <;> rfl
    · simp only [rSwap, h, if_false] at hx; exact routes_A.fst j x hx
  · intro j; by_cases h : j = j₀
    · subst h; simp [rSwap, rC, H_tail_in hj₀, H_head_in hj₀]
    · simp only [rSwap, h, if_false]; exact routes_A.walk j
  · intro j; by_cases h : j = j₀
    · subst h; simp [rSwap, rC, H_head_in hj₀]
    · simp only [rSwap, h, if_false]; exact routes_A.nodup j
  · intro j x hx; by_cases h : j = j₀
    · subst h; simp [rSwap, rC, H_head_in hj₀] at hx; rcases hx with rfl | rfl <;> simp
    · simp only [rSwap, h, if_false] at hx; exact routes_A.heads j x hx

variable {ρ : Fin I.G.arcs.length → List (Fin I.G.arcs.length × Fin 5)}

lemma lift_walk (hρ : Routes ρ) : ∀ {u w : Fin I.G.n} {l : List (Fin I.G.arcs.length)},
    IsWalk (D I) u w l → IsWalk (H I) (gι I u) (gι I w) (l.flatMap ρ) := by
  intro u w l
  induction l generalizing u with
  | nil => intro h; simp only [isWalk_nil] at h; subst h; simp
  | cons j l ih =>
    intro h
    rw [isWalk_cons] at h
    rw [List.flatMap_cons]
    have := hρ.walk j
    rw [h.1] at this
    exact this.append _ (ih h.2)

lemma lift_nodup (hρ : Routes ρ) {u : Fin I.G.n} {l : List (Fin I.G.arcs.length)}
    (hnd : (verts (D I) u l).Nodup) : (verts (H I) (gι I u) (l.flatMap ρ)).Nodup := by
  simp only [verts, List.nodup_cons, List.map_flatMap] at hnd ⊢
  obtain ⟨hu, hl⟩ := hnd
  have hpw : l.Pairwise (fun a b => (D I).head a ≠ (D I).head b) := by
    rw [List.Nodup, List.pairwise_map] at hl; exact hl
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hm
    rcases hρ.heads j _ hx with h | h | h
    · exact gι_ne_gU h
    · exact gι_ne_gW h
    · exact hu (List.mem_map.2 ⟨j, hj, (gι_inj.1 h).symm⟩)
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => hρ.nodup j, ?_⟩
    refine hpw.imp ?_
    intro a b hab
    simp only [Function.onFun]
    intro x hxa hxb
    have ha := hρ.heads a x hxa
    have hb := hρ.heads b x hxb
    rcases ha with rfl | rfl | rfl <;> rcases hb with h | h | h <;> simp at h
    all_goals first
      | exact hab (by rw [h])
      | exact hab (gι_inj.1 h)

lemma mem_lift (hρ : Routes ρ) (l : List (Fin I.G.arcs.length)) (j : Fin I.G.arcs.length) (r : Fin 5) :
    (j, r) ∈ l.flatMap ρ ↔ j ∈ l ∧ (j, r) ∈ ρ j := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j', hj', hx⟩
    have := hρ.fst j' _ hx
    simp only at this; subst this; exact ⟨hj', hx⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, h1, h2⟩

lemma lift_path (hρ : Routes ρ) {s t : Fin I.G.n} {l : List (Fin I.G.arcs.length)}
    (h : IsWalk (D I) s t l) (hnd : (verts (D I) s l).Nodup) :
    (H I).IsPath (gι I s) (gι I t) (l.flatMap ρ).toFinset :=
  isPath_of_walk _ (lift_walk hρ h) (lift_nodup hρ hnd)

end lift

section claims

variable {I : CompletionInst}

/-- **Claim C.9.** If `S ∪ Ē` is identifying for the `s`-`t`-paths of `D`, then
`(S ∖ Ē) ∪ {(u, u_e), (v_e, v) : e ∈ Ē}` is identifying for the `s`-`t`-paths of `D'`. -/
theorem claim_C9 (S : Finset (Fin I.G.arcs.length)) (hS : Ident (D I) I.s I.t (S ∪ I.Ebar)) :
    Ident (H I) (gι I I.s) (gι I I.t)
      ((S ∪ I.Ebar).image (fun j => (j, (0 : Fin 5))) ∪ I.Ebar.image (fun j => (j, (4 : Fin 5)))) := by
  intro P' Q' hP hQ hne
  obtain ⟨l₁, w₁, n₁, rfl⟩ := (isPath_iff _).1 hP
  obtain ⟨l₂, w₂, n₂, rfl⟩ := (isPath_iff _).1 hQ
  by_contra hcon
  push_neg at hcon
  simp only [List.mem_toFinset] at hcon
  have agreeE : ∀ j ∈ I.Ebar, ∀ r : Fin 5, ((j, r) ∈ l₁ ↔ (j, r) ∈ l₂) := by
    intro j hj r
    have h0 := hcon (j, 0) (by simp [hj])
    have h4 := hcon (j, 4) (by simp [hj])
    have d1 := gadget_det w₁ n₁ hj
    have d2 := gadget_det w₂ n₂ hj
    fin_cases r
    · exact h0
    · simp only [Fin.mk_one, Fin.isValue]; rw [d1.1, d2.1, h0, h4]
    · show (j, (2 : Fin 5)) ∈ l₁ ↔ (j, (2 : Fin 5)) ∈ l₂
      rw [d1.2.1, d2.2.1, h0, h4]
    · show (j, (3 : Fin 5)) ∈ l₁ ↔ (j, (3 : Fin 5)) ∈ l₂
      rw [d1.2.2, d2.2.2, h0, h4]
    · exact h4
  have noloop : ∀ {l : List (Fin I.G.arcs.length × Fin 5)},
      IsWalk (H I) (gι I I.s) (gι I I.t) l → (verts (H I) (gι I I.s) l).Nodup →
      ∀ j ∉ I.Ebar, ∀ r : Fin 5, r ≠ 0 → (j, r) ∉ l := by
    intro l w n j hj r hr hm
    apply noLoop (H I) w n _ hm
    rw [H_tail_out hj, H_head_out hj, if_neg hr, if_neg hr]
  have hne' : (proj l₁).toFinset ≠ (proj l₂).toFinset := by
    intro heq
    apply hne
    ext ⟨j, r⟩
    simp only [List.mem_toFinset]
    by_cases hj : j ∈ I.Ebar
    · exact agreeE j hj r
    · by_cases hr : r = 0
      · subst hr
        have := congrArg (fun F => j ∈ F) heq
        simp only [List.mem_toFinset, mem_proj, hj, false_and, false_or, not_false_eq_true,
          true_and, eq_iff_iff] at this
        exact this
      · exact iff_of_false (noloop w₁ n₁ j hj r hr) (noloop w₂ n₂ j hj r hr)
  obtain ⟨e, he, hx⟩ := hS _ _ (proj_path w₁ n₁) (proj_path w₂ n₂) hne'
  simp only [List.mem_toFinset, mem_proj] at hx
  apply hx
  by_cases hE : e ∈ I.Ebar
  · simp only [hE, true_and, not_true_eq_false, false_and, or_false]
    rw [agreeE e hE 3, agreeE e hE 4]
  · have heS : e ∈ S := by
      rcases Finset.mem_union.1 he with h | h
      · exact h
      · exact absurd h hE
    simp only [hE, false_and, false_or, not_false_eq_true, true_and]
    exact hcon (e, 0) (by simp [heS])

/-- **Claim C.10.** If `S'` is identifying for the `s`-`t`-paths of `D'` (and every arc of `Ē` lies
on an `s`-`t`-path of `D`), then `S'` contains at least two arcs of every gadget `B_e`, `e ∈ Ē`,
and `(S' ∩ E) ∪ Ē` is identifying for the `s`-`t`-paths of `D`. -/
theorem claim_C10 (hR : ∀ e ∈ I.Ebar, ∃ P, (D I).IsPath I.s I.t P ∧ e ∈ P)
    (S' : Finset (Fin I.G.arcs.length × Fin 5)) (hS' : Ident (H I) (gι I I.s) (gι I I.t) S') :
    (∀ j ∈ I.Ebar, 2 ≤ (S'.filter (fun x => x.1 = j)).card) ∧
      Ident (D I) I.s I.t ((S'.filter (fun x => x.1 ∉ I.Ebar ∧ x.2 = 0)).image Prod.fst ∪ I.Ebar) := by
  constructor
  · intro j hj
    obtain ⟨P, hP, hjP⟩ := hR j hj
    obtain ⟨l, w, nd, rfl⟩ := (isPath_iff _).1 hP
    rw [List.mem_toFinset] at hjP
    have pA := lift_path routes_A w nd
    have pB := lift_path (routes_B hj) w nd
    have pC := lift_path (routes_C hj) w nd
    -- membership in the three lifts
    have mA : ∀ (j' : Fin I.G.arcs.length) (r : Fin 5), (j', r) ∈ l.flatMap rA ↔ j' ∈ l ∧ (j', r) ∈ rA j' :=
      fun j' r => mem_lift routes_A l j' r
    have mB : ∀ (j' : Fin I.G.arcs.length) (r : Fin 5),
        (j', r) ∈ l.flatMap (rSwap j rB) ↔ j' ∈ l ∧ (j', r) ∈ rSwap j rB j' :=
      fun j' r => mem_lift (routes_B hj) l j' r
    have mC : ∀ (j' : Fin I.G.arcs.length) (r : Fin 5),
        (j', r) ∈ l.flatMap (rSwap j rC) ↔ j' ∈ l ∧ (j', r) ∈ rSwap j rC j' :=
      fun j' r => mem_lift (routes_C hj) l j' r
    have hAB : (l.flatMap rA).toFinset ≠ (l.flatMap (rSwap j rB)).toFinset := by
      intro h; have := congrArg (fun F => (j, (2 : Fin 5)) ∈ F) h
      simp [mA, mB, hjP, rA, rSwap, rB, hj] at this
    have hAC : (l.flatMap rA).toFinset ≠ (l.flatMap (rSwap j rC)).toFinset := by
      intro h; have := congrArg (fun F => (j, (1 : Fin 5)) ∈ F) h
      simp [mA, mC, hjP, rA, rSwap, rC, hj] at this
    have hBC : (l.flatMap (rSwap j rB)).toFinset ≠ (l.flatMap (rSwap j rC)).toFinset := by
      intro h; have := congrArg (fun F => (j, (1 : Fin 5)) ∈ F) h
      simp [mB, mC, hjP, rSwap, rB, rC] at this
    obtain ⟨⟨x1, x2⟩, hx, hxd⟩ := hS' _ _ pA pB hAB
    obtain ⟨⟨y1, y2⟩, hy, hyd⟩ := hS' _ _ pA pC hAC
    obtain ⟨⟨z1, z2⟩, hz, hzd⟩ := hS' _ _ pB pC hBC
    simp only [List.mem_toFinset, mA, mB, mC] at hxd hyd hzd
    have kx : x1 = j ∧ (x2 = 2 ∨ x2 = 3 ∨ x2 = 4) := by
      by_cases h : x1 = j
      · subst h; refine ⟨rfl, ?_⟩
        fin_cases x2 <;> simp [rA, rSwap, rB, hj, hjP] at hxd ⊢
      · exfalso; apply hxd; simp [rSwap, h]
    have ky : y1 = j ∧ (y2 = 0 ∨ y2 = 1 ∨ y2 = 3 ∨ y2 = 4) := by
      by_cases h : y1 = j
      · subst h; refine ⟨rfl, ?_⟩
        fin_cases y2 <;> simp [rA, rSwap, rC, hj, hjP] at hyd ⊢
      · exfalso; apply hyd; simp [rSwap, h]
    have kz : z1 = j ∧ (z2 = 0 ∨ z2 = 1 ∨ z2 = 2) := by
      by_cases h : z1 = j
      · subst h; refine ⟨rfl, ?_⟩
        fin_cases z2 <;> simp [rSwap, rB, rC, hjP] at hzd ⊢
      · exfalso; apply hzd; simp [rSwap, h]
    obtain ⟨hx1, kx⟩ := kx
    obtain ⟨hy1, ky⟩ := ky
    obtain ⟨hz1, kz⟩ := kz
    rw [hx1] at hx; rw [hy1] at hy; rw [hz1] at hz
    by_contra hlt
    push_neg at hlt
    have h1 : (S'.filter (fun x => x.1 = j)).card ≤ 1 := by omega
    rw [Finset.card_le_one] at h1
    have mx : (j, x2) ∈ S'.filter (fun x => x.1 = j) := by simp [hx]
    have my : (j, y2) ∈ S'.filter (fun x => x.1 = j) := by simp [hy]
    have mz : (j, z2) ∈ S'.filter (fun x => x.1 = j) := by simp [hz]
    have exy := h1 _ mx _ my
    have exz := h1 _ mx _ mz
    simp only [Prod.mk.injEq, true_and] at exy exz
    subst exy; subst exz
    rcases kx with rfl | rfl | rfl <;> simp at ky kz
  · intro P Q hP hQ hne
    obtain ⟨l₁, w₁, n₁, rfl⟩ := (isPath_iff _).1 hP
    obtain ⟨l₂, w₂, n₂, rfl⟩ := (isPath_iff _).1 hQ
    by_contra hcon
    push_neg at hcon
    simp only [List.mem_toFinset] at hcon
    have hne' : (l₁.flatMap rA).toFinset ≠ (l₂.flatMap rA).toFinset := by
      intro h
      apply hne
      ext j
      have := congrArg (fun F => (j, (0 : Fin 5)) ∈ F) h
      by_cases hj : j ∈ I.Ebar <;>
        simpa [List.mem_toFinset, mem_lift routes_A, rA, hj] using this
    obtain ⟨⟨j, r⟩, hx, hxd⟩ := hS' _ _ (lift_path routes_A w₁ n₁) (lift_path routes_A w₂ n₂) hne'
    simp only [List.mem_toFinset, mem_lift routes_A] at hxd
    apply hxd
    by_cases hj : j ∈ I.Ebar
    · rw [hcon j (Finset.mem_union_right _ hj)]
    · by_cases hr : r = 0
      · subst hr
        rw [hcon j (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, 0), by simp [hx, hj], rfl⟩))]
      · have : (j, r) ∉ rA j := by simp [rA, hj, hr]
        simp [this]

end claims

end IC411

-- ===== IC411C =====


open IdentifyControl

namespace IC411

open IC46

/-- arcs of `bundleInst I` are indexed by `Fin m × Fin 5` -/
def arcEquiv (I : CompletionInst) : Fin (bundleInst I).G.arcs.length ≃ Fin I.G.arcs.length × Fin 5 :=
  (finCongr (List.length_ofFn)).trans finProdFinEquiv.symm

lemma arcEquiv_tail (I : CompletionInst) (x : Fin (bundleInst I).G.arcs.length) :
    (H I).tail (arcEquiv I x) = (bundleInst I).G.toDigraph.tail x := by
  simp only [DigraphInst.toDigraph, bundleInst, bundleDigraph, List.get_ofFn]; rfl

lemma arcEquiv_head (I : CompletionInst) (x : Fin (bundleInst I).G.arcs.length) :
    (H I).head (arcEquiv I x) = (bundleInst I).G.toDigraph.head x := by
  simp only [DigraphInst.toDigraph, bundleInst, bundleDigraph, List.get_ofFn]; rfl

theorem bundle_correct (I : CompletionInst)
    (hR : ∀ e ∈ I.Ebar, ∃ P, I.G.toDigraph.IsPath I.s I.t P ∧ e ∈ P) :
    (∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
        IsIdentifying (I.G.toDigraph.Xpath I.s I.t) (S ∪ I.Ebar)) ↔
      ∃ S' : Finset (Fin (bundleInst I).G.arcs.length), S'.card ≤ (bundleInst I).k ∧
        IsIdentifying ((bundleInst I).G.toDigraph.Xpath (bundleInst I).s (bundleInst I).t) S' := by
  have key : ∀ S' : Finset (Fin (bundleInst I).G.arcs.length),
      IsIdentifying ((bundleInst I).G.toDigraph.Xpath (bundleInst I).s (bundleInst I).t) S' ↔
        Ident (H I) (gι I I.s) (gι I I.t) (S'.map (arcEquiv I).toEmbedding) := by
    intro S'
    rw [ident_iff]
    exact (ident_map _ (H I) (arcEquiv I) (arcEquiv_tail I) (arcEquiv_head I) _ _ _).symm
  constructor
  · rintro ⟨S, hk, hS⟩
    rw [ident_iff] at hS
    set T := (S ∪ I.Ebar).image (fun j => (j, (0 : Fin 5))) ∪
      I.Ebar.image (fun j => (j, (4 : Fin 5))) with hT
    refine ⟨T.map (arcEquiv I).symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.card_map]
      have h1 : T.card ≤ ((S ∪ I.Ebar).image (fun j => (j, (0 : Fin 5)))).card +
          (I.Ebar.image (fun j => (j, (4 : Fin 5)))).card := Finset.card_union_le _ _
      have h2 := Finset.card_image_le (s := S ∪ I.Ebar) (f := fun j => (j, (0 : Fin 5)))
      have h3 := Finset.card_image_le (s := I.Ebar) (f := fun j => (j, (4 : Fin 5)))
      have h4 := Finset.card_union_le S I.Ebar
      show T.card ≤ I.k + 2 * I.Ebar.card
      omega
    · rw [key]
      have : (T.map (arcEquiv I).symm.toEmbedding).map (arcEquiv I).toEmbedding = T := by
        ext x; simp [Finset.mem_map_equiv]
      rw [this]
      exact claim_C9 S hS
  · rintro ⟨S', hk, hS'⟩
    rw [key] at hS'
    obtain ⟨T, hT⟩ : ∃ T, T = S'.map (arcEquiv I).toEmbedding := ⟨_, rfl⟩
    rw [← hT] at hS'
    have hTc : T.card = S'.card := by rw [hT]; exact Finset.card_map _
    obtain ⟨h2, hid⟩ := claim_C10 hR T hS'
    have hid' : IsIdentifying ((D I).Xpath I.s I.t)
        ((T.filter (fun x => x.1 ∉ I.Ebar ∧ x.2 = 0)).image Prod.fst ∪ I.Ebar) :=
      (ident_iff _ _ _ _).2 hid
    refine ⟨_, ?_, hid'⟩
    have hA := Finset.card_image_le (s := T.filter (fun x => x.1 ∉ I.Ebar ∧ x.2 = 0)) (f := Prod.fst)
    have hdisj : Disjoint (T.filter (fun x => x.1 ∉ I.Ebar ∧ x.2 = 0))
        (T.filter (fun x => x.1 ∈ I.Ebar)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h3; exact h1.1 h3
    have hsub := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset (fun x => x.1 ∉ I.Ebar ∧ x.2 = 0) T)
        (Finset.filter_subset (fun x => x.1 ∈ I.Ebar) T))
    rw [Finset.card_union_of_disjoint hdisj] at hsub
    have hfib : (T.filter (fun x => x.1 ∈ I.Ebar)).card = ∑ j ∈ I.Ebar,
        ((T.filter (fun x => x.1 ∈ I.Ebar)).filter (fun x => x.1 = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => (Finset.mem_filter.1 hx).2)
    have hsum : I.Ebar.card * 2 ≤ ∑ j ∈ I.Ebar,
        ((T.filter (fun x => x.1 ∈ I.Ebar)).filter (fun x => x.1 = j)).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      have : (T.filter (fun x => x.1 ∈ I.Ebar)).filter (fun x => x.1 = j) =
          T.filter (fun x => x.1 = j) := by
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hj⟩, h3⟩
      rw [this]; exact h2 j hj
    have hk' : S'.card ≤ I.k + 2 * I.Ebar.card := hk
    omega

end IC411


open IdentifyControl in
theorem solution (I : CompletionInst)
    (hR : ∀ e ∈ I.Ebar, ∃ P, I.G.toDigraph.IsPath I.s I.t P ∧ e ∈ P) :
    (∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
        IsIdentifying (I.G.toDigraph.Xpath I.s I.t) (S ∪ I.Ebar)) ↔
      ∃ S' : Finset (Fin (bundleInst I).G.arcs.length), S'.card ≤ (bundleInst I).k ∧
        IsIdentifying ((bundleInst I).G.toDigraph.Xpath (bundleInst I).s (bundleInst I).t) S' :=
  IC411.bundle_correct I hR
