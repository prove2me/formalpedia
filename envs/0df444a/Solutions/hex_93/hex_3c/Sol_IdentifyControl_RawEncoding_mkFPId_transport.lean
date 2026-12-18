-- Prove2me | solution 1 for IdentifyControl.RawEncoding.mkFPId_transport
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:25:33.556536+00:00
-- url     : https://prove2.me/submissions/7cfa6bd0-880f-424f-ab94-d5eb6904e6b6

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding
import Definitions.hex_35.hex_f2.Def_IdentifyControl_RawEncodingFP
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

-- ===== Solutions/ICR0.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

/-! # Transport of paths along an injective node map and an arc bijection -/

namespace ICR

section emb

variable {V₁ E₁ V₂ E₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : Digraph V₁ E₁) (G₂ : Digraph V₂ E₂) (ι : V₁ → V₂) (hι : Function.Injective ι) (ψ : E₁ ≃ E₂)
  (ht : ∀ x, G₂.tail (ψ x) = ι (G₁.tail x)) (hh : ∀ x, G₂.head (ψ x) = ι (G₁.head x))
include hι ht hh

lemma loc_emb {u w : V₁} {P : Finset E₁} :
    ICT.Loc G₂ (ι u) (ι w) (P.map ψ.toEmbedding) ↔ ICT.Loc G₁ u w P := by
  have mem : ∀ a, ψ a ∈ P.map ψ.toEmbedding ↔ a ∈ P := fun a => by simp [Finset.mem_map_equiv]
  have mem' : ∀ y, y ∈ P.map ψ.toEmbedding ↔ ψ.symm y ∈ P := fun y => by simp [Finset.mem_map_equiv]
  constructor
  · intro h
    refine ⟨fun e => h.ne (by rw [e]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      have := h.ut _ ((mem a).2 ha) _ ((mem b).2 hb) (by rw [ht, ht, hab])
      exact ψ.injective this
    · intro a ha b hb hab
      have := h.uh _ ((mem a).2 ha) _ ((mem b).2 hb) (by rw [hh, hh, hab])
      exact ψ.injective this
    · obtain ⟨y, hy, hyt⟩ := h.st
      refine ⟨ψ.symm y, (mem' y).1 hy, hι ?_⟩
      rw [← ht]; simpa using hyt
    · intro a ha hs
      exact h.nh _ ((mem a).2 ha) (by rw [hh, hs])
    · intro a ha hs
      exact h.nt _ ((mem a).2 ha) (by rw [ht, hs])
    · intro a ha hw
      obtain ⟨y, hy, hyt⟩ := h.succ _ ((mem a).2 ha) (by rw [hh]; exact fun e => hw (hι e))
      refine ⟨ψ.symm y, (mem' y).1 hy, hι ?_⟩
      rw [← ht, ← hh]; simpa using hyt
    · intro a ha hs
      obtain ⟨y, hy, hyh⟩ := h.pred _ ((mem a).2 ha) (by rw [ht]; exact fun e => hs (hι e))
      refine ⟨ψ.symm y, (mem' y).1 hy, hι ?_⟩
      rw [← hh, ← ht]; simpa using hyh
    · obtain ⟨π, hπ⟩ := h.pot
      refine ⟨fun v => π (ι v), fun a ha => ?_⟩
      have := hπ _ ((mem a).2 ha)
      rwa [ht, hh] at this
  · intro h
    refine ⟨fun e => h.ne (hι e), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [mem'] at ha hb
      rw [← ψ.apply_symm_apply a, ← ψ.apply_symm_apply b, ht, ht] at hab
      have := h.ut _ ha _ hb (hι hab)
      simpa using congrArg ψ this
    · intro a ha b hb hab
      rw [mem'] at ha hb
      rw [← ψ.apply_symm_apply a, ← ψ.apply_symm_apply b, hh, hh] at hab
      have := h.uh _ ha _ hb (hι hab)
      simpa using congrArg ψ this
    · obtain ⟨a, ha, has⟩ := h.st
      exact ⟨ψ a, (mem a).2 ha, by rw [ht, has]⟩
    · intro y hy hs
      rw [mem'] at hy
      rw [← ψ.apply_symm_apply y, hh] at hs
      exact h.nh _ hy (hι hs)
    · intro y hy hs
      rw [mem'] at hy
      rw [← ψ.apply_symm_apply y, ht] at hs
      exact h.nt _ hy (hι hs)
    · intro y hy hw
      rw [mem'] at hy
      rw [← ψ.apply_symm_apply y, hh] at hw ⊢
      obtain ⟨b, hb, hbt⟩ := h.succ _ hy (fun e => hw (by rw [e]))
      exact ⟨ψ b, (mem b).2 hb, by rw [ht, hbt]⟩
    · intro y hy hs
      rw [mem'] at hy
      rw [← ψ.apply_symm_apply y, ht] at hs ⊢
      obtain ⟨b, hb, hbh⟩ := h.pred _ hy (fun e => hs (by rw [e]))
      exact ⟨ψ b, (mem b).2 hb, by rw [hh, hbh]⟩
    · classical
      obtain ⟨π, hπ⟩ := h.pot
      let π₂ : V₂ → ℕ := fun v => if hv : ∃ x, ι x = v then π hv.choose else 0
      have hπ₂ : ∀ x, π₂ (ι x) = π x := by
        intro x
        have hv : ∃ x', ι x' = ι x := ⟨x, rfl⟩
        simp only [π₂, dif_pos hv]
        rw [hι hv.choose_spec]
      refine ⟨π₂, fun y hy => ?_⟩
      rw [mem'] at hy
      rw [← ψ.apply_symm_apply y, ht, hh, hπ₂, hπ₂]
      exact hπ _ hy

lemma isPath_emb {u w : V₁} (huw : u ≠ w) {P : Finset E₁} :
    G₂.IsPath (ι u) (ι w) (P.map ψ.toEmbedding) ↔ G₁.IsPath u w P := by
  rw [ICT.isPath_iff_loc _ (fun e => huw (hι e)), ICT.isPath_iff_loc _ huw]
  exact loc_emb G₁ G₂ ι hι ψ ht hh

lemma isPath_emb' {u w : V₁} (huw : u ≠ w) {P : Finset E₂} :
    G₂.IsPath (ι u) (ι w) P ↔ G₁.IsPath u w (P.map ψ.symm.toEmbedding) := by
  rw [← isPath_emb G₁ G₂ ι hι ψ ht hh huw]
  congr!
  ext e; simp [Finset.mem_map_equiv]

lemma ident_emb {s t : V₁} (hst : s ≠ t) (S : Finset E₁) :
    IC411.Ident G₂ (ι s) (ι t) (S.map ψ.toEmbedding) ↔ IC411.Ident G₁ s t S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map ψ.toEmbedding) (Q.map ψ.toEmbedding)
      ((isPath_emb G₁ G₂ ι hι ψ ht hh hst).2 hP) ((isPath_emb G₁ G₂ ι hι ψ ht hh hst).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    rw [isPath_emb' G₁ G₂ ι hι ψ ht hh hst] at hP hQ
    obtain ⟨e, he, hx⟩ := h _ _ hP hQ (fun h' => hne (by
      have := congrArg (fun F => F.map ψ.toEmbedding) h'
      simpa [Finset.map_map] using this))
    refine ⟨ψ e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

/-- the identification problem transfers along the numbering -/
theorem budget_emb {s t : V₁} (hst : s ≠ t) (Eb₁ : Finset E₁) (Eb₂ : Finset E₂)
    (hEb : Eb₂ = Eb₁.map ψ.toEmbedding) (k : ℕ) :
    (∃ S : Finset E₂, S.card ≤ k ∧ IsIdentifying (G₂.Xpath (ι s) (ι t)) (S ∪ Eb₂)) ↔
    (∃ S : Finset E₁, S.card ≤ k ∧ IsIdentifying (G₁.Xpath s t) (S ∪ Eb₁)) := by
  simp only [IC411.ident_iff]
  constructor
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.map ψ.symm.toEmbedding, by simpa using hk, ?_⟩
    rw [← ident_emb G₁ G₂ ι hι ψ ht hh hst]
    convert hS using 1
    ext y; simp [hEb, Finset.mem_map_equiv]
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.map ψ.toEmbedding, by simpa using hk, ?_⟩
    rw [← ident_emb G₁ G₂ ι hι ψ ht hh hst] at hS
    convert hS using 1
    ext y; simp [hEb, Finset.mem_map_equiv]

theorem restr_emb {s t : V₁} (hst : s ≠ t) (Eb₁ : Finset E₁) (Eb₂ : Finset E₂)
    (hEb : Eb₂ = Eb₁.map ψ.toEmbedding)
    (h : ∀ x ∈ Eb₁, ∃ P, G₁.IsPath s t P ∧ x ∈ P) :
    ∀ y ∈ Eb₂, ∃ P, G₂.IsPath (ι s) (ι t) P ∧ y ∈ P := by
  intro y hy
  rw [hEb, Finset.mem_map_equiv] at hy
  obtain ⟨P, hP, hyP⟩ := h _ hy
  refine ⟨P.map ψ.toEmbedding, (isPath_emb G₁ G₂ ι hι ψ ht hh hst).2 hP, ?_⟩
  simpa [Finset.mem_map_equiv] using hyP

end emb

end ICR

end

-- ===== Solutions/M_RepAt.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl
open IdentifyControl.RawEncoding

namespace ICR
variable {V E : Type} [DecidableEq V] [DecidableEq E]
section facts
variable {D : Digraph V E} {s t : V} {L : List (E × E)} {Eb : E → Bool} {ι : V → ℕ} {enum : List E}
  {r : RFP} (h : RepAt D s t L Eb ι enum r)
include h

lemma RepAt.lenA : r.2.1.length = enum.length := by rw [h.2.2.2.2.1]; simp

lemma RepAt.lenP : r.2.2.2.2.1.length = L.length := by rw [h.2.2.2.2.2.2.2.1]; simp

lemma RepAt.getA (e : E) : r.2.1.getD (enum.idxOf e) (0, 0) = (ι (D.tail e), ι (D.head e)) := by
  have hm := h.2.2.2.1 e
  rw [h.2.2.2.2.1, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_iff.2 hm)]
  simp [List.getElem_idxOf]

lemma RepAt.getB (e : E) : r.2.2.2.2.2.getD (enum.idxOf e) false = Eb e := by
  have hm := h.2.2.2.1 e
  rw [h.2.2.2.2.2.2.2.2, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_iff.2 hm)]
  simp [List.getElem_idxOf]

lemma RepAt.getP (j : ℕ) (hj : j < L.length) :
    r.2.2.2.2.1.getD j (0, 0) = (enum.idxOf L[j].1, enum.idxOf L[j].2) := by
  rw [h.2.2.2.2.2.2.2.1, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

end facts
end ICR

end

-- ===== Solutions/ICFP0.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl
open IdentifyControl.RawEncoding

/-! # Transport of forbidden-pair instances along a numbering -/

namespace ICFP

section emb

variable {V₁ E₁ V₂ E₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : Digraph V₁ E₁) (G₂ : Digraph V₂ E₂) (ι : V₁ → V₂) (hι : Function.Injective ι) (ψ : E₁ ≃ E₂)
  (ht : ∀ x, G₂.tail (ψ x) = ι (G₁.tail x)) (hh : ∀ x, G₂.head (ψ x) = ι (G₁.head x))
include hι ht hh

omit hι ht hh in
lemma map_symm_map (g : Finset E₁) : (g.map ψ.toEmbedding).map ψ.symm.toEmbedding = g := by
  ext; simp [Finset.mem_map_equiv]

omit hι ht hh in
lemma map_map_symm (f : Finset E₂) : (f.map ψ.symm.toEmbedding).map ψ.toEmbedding = f := by
  ext; simp [Finset.mem_map_equiv]

lemma validPath_emb {u w : V₁} (huw : u ≠ w) (F₁ : Set (Finset E₁)) (F₂ : Set (Finset E₂))
    (hF : ∀ f, f ∈ F₂ ↔ f.map ψ.symm.toEmbedding ∈ F₁) {P : Finset E₂} :
    G₂.IsValidPath (ι u) (ι w) F₂ P ↔ G₁.IsValidPath u w F₁ (P.map ψ.symm.toEmbedding) := by
  unfold Digraph.IsValidPath
  rw [ICR.isPath_emb' G₁ G₂ ι hι ψ ht hh huw]
  apply and_congr Iff.rfl
  constructor
  · intro h g hg hsub
    apply h (g.map ψ.toEmbedding) ((hF _).2 (by rw [map_symm_map]; exact hg))
    rw [← map_map_symm ψ P]
    exact Finset.map_subset_map.2 hsub
  · intro h f hf hsub
    exact h _ ((hF f).1 hf) (Finset.map_subset_map.2 hsub)

lemma validPath_emb' {u w : V₁} (huw : u ≠ w) (F₁ : Set (Finset E₁)) (F₂ : Set (Finset E₂))
    (hF : ∀ f, f ∈ F₂ ↔ f.map ψ.symm.toEmbedding ∈ F₁) {P : Finset E₁} :
    G₂.IsValidPath (ι u) (ι w) F₂ (P.map ψ.toEmbedding) ↔ G₁.IsValidPath u w F₁ P := by
  rw [validPath_emb G₁ G₂ ι hι ψ ht hh huw F₁ F₂ hF, map_symm_map]

/-- the interdiction problem transfers along the numbering -/
theorem interdict_emb {s t : V₁} (hst : s ≠ t) (F₁ : Set (Finset E₁)) (F₂ : Set (Finset E₂))
    (hF : ∀ f, f ∈ F₂ ↔ f.map ψ.symm.toEmbedding ∈ F₁) (k : ℕ) :
    (∃ S : Finset E₂, S.card ≤ k ∧ ∀ P, G₂.IsValidPath (ι s) (ι t) F₂ P → (S ∩ P).Nonempty) ↔
    (∃ S : Finset E₁, S.card ≤ k ∧ ∀ P, G₁.IsValidPath s t F₁ P → (S ∩ P).Nonempty) := by
  constructor
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.map ψ.symm.toEmbedding, by simpa using hk, fun P hP => ?_⟩
    obtain ⟨e, he⟩ := hS _ ((validPath_emb' G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF).2 hP)
    rw [Finset.mem_inter] at he
    refine ⟨ψ.symm e, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
    · simpa [Finset.mem_map_equiv] using he.1
    · have := he.2; simp [Finset.mem_map_equiv] at this; exact this
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.map ψ.toEmbedding, by simpa using hk, fun P hP => ?_⟩
    obtain ⟨e, he⟩ := hS _ ((validPath_emb G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF).1 hP)
    rw [Finset.mem_inter] at he
    refine ⟨ψ e, Finset.mem_inter.2 ⟨Finset.mem_map_of_mem _ he.1, ?_⟩⟩
    have := he.2; simp [Finset.mem_map_equiv] at this; exact this

theorem cover_emb {s t : V₁} (hst : s ≠ t) (F₁ : Set (Finset E₁)) (F₂ : Set (Finset E₂))
    (hF : ∀ f, f ∈ F₂ ↔ f.map ψ.symm.toEmbedding ∈ F₁)
    (h : ∀ e, ∃ P, G₁.IsValidPath s t F₁ P ∧ e ∈ P) :
    ∀ e, ∃ P, G₂.IsValidPath (ι s) (ι t) F₂ P ∧ e ∈ P := by
  intro e
  obtain ⟨P, hP, heP⟩ := h (ψ.symm e)
  refine ⟨P.map ψ.toEmbedding, (validPath_emb' G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF).2 hP, ?_⟩
  simpa [Finset.mem_map_equiv] using heP

theorem dag_emb (hG : G₁.IsDAG) : G₂.IsDAG := by
  rintro C ⟨m, v, a, hv, ha, -⟩
  apply hG ((Finset.univ.image a).map ψ.symm.toEmbedding)
  refine ⟨m, fun i => G₁.tail (ψ.symm (a i)), fun i => ψ.symm (a i), ?_, ?_, ?_⟩
  · intro i j hij
    apply hv
    have h1 := ht (ψ.symm (a i))
    have h2 := ht (ψ.symm (a j))
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [← (ha i).1, ← (ha j).1, h1, h2]
    exact congrArg ι hij
  · intro i
    refine ⟨rfl, ?_⟩
    apply hι
    have h1 := hh (ψ.symm (a i))
    have h2 := ht (ψ.symm (a (i + 1)))
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, (ha i).2, (ha (i + 1)).1]
  · ext e
    simp only [Finset.mem_map_equiv, Finset.mem_image, Finset.mem_univ, true_and,
      Equiv.symm_symm]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [hi]; simp⟩, fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; simp⟩⟩

end emb

/-! ### The coded instance `mkFP rf k` -/

lemma filterMap_eq_map {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (hf : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons, hf a (List.mem_cons_self), List.map_cons,
      ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]

section coded

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Digraph V E} {s t : V} {L : List (E × E)} {Eb : E → Bool} {ι : V → ℕ} {enum : List E}
  {rf : RFP} (h : RepAt G s t L Eb ι enum rf)
include h

lemma len0 : (mkC rf 0).G.arcs.length = enum.length := by
  simp [mkC, ICR.RepAt.lenA h]

/-- the arc bijection -/
def eqv : E ≃ Fin (mkC rf 0).G.arcs.length where
  toFun e := ⟨enum.idxOf e, by rw [len0 h]; exact List.idxOf_lt_length_iff.2 (h.2.2.2.1 e)⟩
  invFun i := enum[i.val]'(by rw [← len0 h]; exact i.isLt)
  left_inv e := by simp [List.getElem_idxOf]
  right_inv i := by ext; simp [h.2.2.1.idxOf_getElem]

lemma eqv_val (e : E) : ((eqv h) e).val = enum.idxOf e := rfl

lemma ι'_inj : Function.Injective (fun v => cl rf.1 (ι v)) := by
  intro v w hvw
  have h1 := h.2.1 v; have h2 := h.2.1 w
  simp only [cl, Fin.mk.injEq] at hvw
  exact h.1 (by omega)

omit h in
lemma tail0 (i : Fin (mkC rf 0).G.arcs.length) :
    (mkC rf 0).G.toDigraph.tail i = cl rf.1 (rf.2.1.getD i.val (0, 0)).1 := by
  have hi : i.val < rf.2.1.length := by simpa [mkC] using i.isLt
  simp [DigraphInst.toDigraph, mkC, List.getElem?_eq_getElem hi]

omit h in
lemma head0 (i : Fin (mkC rf 0).G.arcs.length) :
    (mkC rf 0).G.toDigraph.head i = cl rf.1 (rf.2.1.getD i.val (0, 0)).2 := by
  have hi : i.val < rf.2.1.length := by simpa [mkC] using i.isLt
  simp [DigraphInst.toDigraph, mkC, List.getElem?_eq_getElem hi]

lemma ht0 (e : E) : (mkC rf 0).G.toDigraph.tail (eqv h e) = cl rf.1 (ι (G.tail e)) := by
  rw [tail0, eqv_val, ICR.RepAt.getA h]

lemma hh0 (e : E) : (mkC rf 0).G.toDigraph.head (eqv h e) = cl rf.1 (ι (G.head e)) := by
  rw [head0, eqv_val, ICR.RepAt.getA h]

lemma pairsOf_eq (hL : ∀ p ∈ L, p.1 ≠ p.2) :
    pairsOf rf = L.map (fun p => (eqv h p.1, eqv h p.2)) := by
  unfold pairsOf
  rw [h.2.2.2.2.2.2.2.1, List.filterMap_map]
  have key : ∀ p ∈ L, (fun q : ℕ × ℕ =>
      if hq : q.1 < (mkC rf 0).G.arcs.length ∧ q.2 < (mkC rf 0).G.arcs.length ∧ q.1 ≠ q.2 then
        some ((⟨q.1, hq.1⟩ : Fin _), (⟨q.2, hq.2.1⟩ : Fin _)) else none)
      ((fun p : E × E => (enum.idxOf p.1, enum.idxOf p.2)) p) =
      some (eqv h p.1, eqv h p.2) := by
    intro p hp
    have h1 := ((eqv h) p.1).isLt
    have h2 := ((eqv h) p.2).isLt
    have h3 : enum.idxOf p.1 ≠ enum.idxOf p.2 := by
      intro he
      apply hL p hp
      have := congrArg (eqv h).symm (Fin.ext (show ((eqv h) p.1).val = ((eqv h) p.2).val from he))
      simpa using this
    simp only
    rw [dif_pos ⟨h1, h2, h3⟩]
    rfl
  exact filterMap_eq_map _ _ _ key

lemma mem_pairs (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) (f : Finset (Fin (mkC rf 0).G.arcs.length)) :
    f ∈ (mkFP rf k).pairs ↔ f.map (eqv h).symm.toEmbedding ∈ ThreeCopies.FpL L := by
  show (∃ p ∈ pairsOf rf, f = {p.1, p.2}) ↔ ∃ p ∈ L, f.map (eqv h).symm.toEmbedding = {p.1, p.2}
  rw [pairsOf_eq h hL]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    ext x; simp
  · rintro ⟨q, hq, hf⟩
    refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
    rw [← map_map_symm (eqv h) f, hf]
    ext x; simp [Finset.mem_map_equiv]

lemma s0 : (mkC rf 0).s = cl rf.1 (ι s) := by simp [mkC, h.2.2.2.2.2.1]
lemma t0 : (mkC rf 0).t = cl rf.1 (ι t) := by simp [mkC, h.2.2.2.2.2.2.1]

/-- **Transport for Theorem C.1.** -/
theorem fp_C (hst : s ≠ t) (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) :
    ((∃ S : Finset (Fin (mkFP rf k).G.arcs.length), S.card ≤ (mkFP rf k).k ∧
        ∀ P, (mkFP rf k).G.toDigraph.IsValidPath (mkFP rf k).s (mkFP rf k).t (mkFP rf k).pairs P →
          (S ∩ P).Nonempty) ↔
      (∃ S : Finset E, S.card ≤ k ∧
        ∀ P, G.IsValidPath s t (ThreeCopies.FpL L) P → (S ∩ P).Nonempty)) ∧
    (G.IsDAG → (mkFP rf k).G.toDigraph.IsDAG) ∧
    ((∀ e, ∃ P, G.IsValidPath s t (ThreeCopies.FpL L) P ∧ e ∈ P) →
      ∀ e, ∃ P, (mkFP rf k).G.toDigraph.IsValidPath (mkFP rf k).s (mkFP rf k).t (mkFP rf k).pairs P ∧
        e ∈ P) := by
  have hs : (mkFP rf k).s = cl rf.1 (ι s) := s0 h
  have ht : (mkFP rf k).t = cl rf.1 (ι t) := t0 h
  rw [hs, ht]
  refine ⟨interdict_emb G (mkC rf 0).G.toDigraph (fun v => cl rf.1 (ι v)) (ι'_inj h) (eqv h)
      (ht0 h) (hh0 h) hst _ _ (mem_pairs h hL k) k,
    dag_emb G (mkC rf 0).G.toDigraph (fun v => cl rf.1 (ι v)) (ι'_inj h) (eqv h) (ht0 h) (hh0 h),
    cover_emb G (mkC rf 0).G.toDigraph (fun v => cl rf.1 (ι v)) (ι'_inj h) (eqv h)
      (ht0 h) (hh0 h) hst _ _ (mem_pairs h hL k)⟩

end coded

end ICFP

end

-- ===== Solutions/ICFP2.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IdentifyControl.RawEncoding

/-! # Transport of the identification problem with forbidden pairs (Theorem C.2) -/

namespace ICFP

section identV

variable {V E : Type} [DecidableEq E] (G : Digraph V E)

/-- identification of valid-path vectors, in terms of arc sets -/
def IdentV (s t : V) (F : Set (Finset E)) (S : Finset E) : Prop :=
  ∀ P Q, G.IsValidPath s t F P → G.IsValidPath s t F Q → P ≠ Q → ∃ e ∈ S, ¬ (e ∈ P ↔ e ∈ Q)

lemma identV_iff (s t : V) (F : Set (Finset E)) (S : Finset E) :
    IsIdentifying (G.XvalidPath s t F) S ↔ IdentV G s t F S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e, he, hx⟩ := h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ (fun h' => hne (IC411.indicator_inj h'))
    exact ⟨e, he, (IC411.indicator_ne_iff P Q e).1 hx⟩
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨e, he, hx⟩ := h P Q hP hQ (fun h' => hne (by rw [h']))
    exact ⟨e, he, (IC411.indicator_ne_iff P Q e).2 hx⟩

end identV

section emb2

variable {V₁ E₁ V₂ E₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : Digraph V₁ E₁) (G₂ : Digraph V₂ E₂) (ι : V₁ → V₂) (hι : Function.Injective ι) (ψ : E₁ ≃ E₂)
  (ht : ∀ x, G₂.tail (ψ x) = ι (G₁.tail x)) (hh : ∀ x, G₂.head (ψ x) = ι (G₁.head x))
include hι ht hh

lemma identV_emb {s t : V₁} (hst : s ≠ t) (F₁ : Set (Finset E₁)) (F₂ : Set (Finset E₂))
    (hF : ∀ f, f ∈ F₂ ↔ f.map ψ.symm.toEmbedding ∈ F₁) (S : Finset E₁) :
    IdentV G₂ (ι s) (ι t) F₂ (S.map ψ.toEmbedding) ↔ IdentV G₁ s t F₁ S := by
  constructor
  · intro h P Q hP hQ hne
    obtain ⟨e₂, he₂, hx⟩ := h (P.map ψ.toEmbedding) (Q.map ψ.toEmbedding)
      ((validPath_emb' G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF).2 hP)
      ((validPath_emb' G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF).2 hQ)
      (fun h' => hne (Finset.map_injective _ h'))
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 he₂
    refine ⟨e, he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx
  · intro h P₂ Q₂ hP hQ hne
    rw [validPath_emb G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF] at hP hQ
    obtain ⟨e, he, hx⟩ := h _ _ hP hQ (fun h' => hne (by
      have := congrArg (fun F => F.map ψ.toEmbedding) h'
      simpa [Finset.map_map] using this))
    refine ⟨ψ e, Finset.mem_map_of_mem _ he, ?_⟩
    simpa [Finset.mem_map_equiv] using hx

theorem identB_emb {s t : V₁} (hst : s ≠ t) (F₁ : Set (Finset E₁)) (F₂ : Set (Finset E₂))
    (hF : ∀ f, f ∈ F₂ ↔ f.map ψ.symm.toEmbedding ∈ F₁) (Eb₁ : Finset E₁) (Eb₂ : Finset E₂)
    (hEb : Eb₂ = Eb₁.map ψ.toEmbedding) (k : ℕ) :
    (∃ S : Finset E₂, S.card ≤ k ∧ IsIdentifying (G₂.XvalidPath (ι s) (ι t) F₂) (S ∪ Eb₂)) ↔
    (∃ S : Finset E₁, S.card ≤ k ∧ IsIdentifying (G₁.XvalidPath s t F₁) (S ∪ Eb₁)) := by
  simp only [identV_iff]
  constructor
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.map ψ.symm.toEmbedding, by simpa using hk, ?_⟩
    rw [← identV_emb G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF]
    convert hS using 1
    ext y; simp [hEb, Finset.mem_map_equiv]
  · rintro ⟨S, hk, hS⟩
    refine ⟨S.map ψ.toEmbedding, by simpa using hk, ?_⟩
    rw [← identV_emb G₁ G₂ ι hι ψ ht hh hst F₁ F₂ hF] at hS
    convert hS using 1
    ext y; simp [hEb, Finset.mem_map_equiv]

end emb2

section coded2

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Digraph V E} {s t : V} {L : List (E × E)} {Eb : E → Bool} {ι : V → ℕ} {enum : List E}
  {rf : RFP} (h : RepAt G s t L Eb ι enum rf)
include h

lemma Eb0 : (mkC rf 0).Ebar = (Finset.univ.filter (fun e => Eb e = true)).map (eqv h).toEmbedding := by
  ext i
  have : enum.idxOf ((eqv h).symm i) = i.val := by
    have := congrArg Fin.val ((eqv h).apply_symm_apply i)
    rwa [eqv_val] at this
  rw [Finset.mem_map_equiv, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [← ICR.RepAt.getB h ((eqv h).symm i), this]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma mem_pairsId (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) (f : Finset (Fin (mkC rf 0).G.arcs.length)) :
    f ∈ (mkFPId rf k).pairs ↔ f.map (eqv h).symm.toEmbedding ∈ ThreeCopies.FpL L :=
  mem_pairs h hL k f

/-- **Transport for Theorem C.2.** -/
theorem fpid_C (hst : s ≠ t) (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) :
    ((∃ S : Finset (Fin (mkFPId rf k).G.arcs.length), S.card ≤ (mkFPId rf k).k ∧
        IsIdentifying ((mkFPId rf k).G.toDigraph.XvalidPath (mkFPId rf k).s (mkFPId rf k).t
          (mkFPId rf k).pairs) (S ∪ (mkFPId rf k).Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧
        IsIdentifying (G.XvalidPath s t (ThreeCopies.FpL L)) (S ∪ Finset.univ.filter (fun e => Eb e = true)))) ∧
    (G.IsDAG → (mkFPId rf k).G.toDigraph.IsDAG) ∧
    ((∀ e, ∃ P, G.IsValidPath s t (ThreeCopies.FpL L) P ∧ e ∈ P) →
      ∀ e, ∃ P, (mkFPId rf k).G.toDigraph.IsValidPath (mkFPId rf k).s (mkFPId rf k).t
        (mkFPId rf k).pairs P ∧ e ∈ P) ∧
    ((∀ p ∈ L, Eb p.2 = true) → ∀ f ∈ (mkFPId rf k).pairs, (f ∩ (mkFPId rf k).Ebar).Nonempty) := by
  have hs : (mkFPId rf k).s = cl rf.1 (ι s) := s0 h
  have ht : (mkFPId rf k).t = cl rf.1 (ι t) := t0 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs, ht]
    exact identB_emb G (mkC rf 0).G.toDigraph (fun v => cl rf.1 (ι v)) (ι'_inj h) (eqv h)
      (ht0 h) (hh0 h) hst _ _ (mem_pairsId h hL k) _ _ (Eb0 h) k
  · exact dag_emb G (mkC rf 0).G.toDigraph (fun v => cl rf.1 (ι v)) (ι'_inj h) (eqv h) (ht0 h) (hh0 h)
  · rw [hs, ht]
    exact cover_emb G (mkC rf 0).G.toDigraph (fun v => cl rf.1 (ι v)) (ι'_inj h) (eqv h)
      (ht0 h) (hh0 h) hst _ _ (mem_pairsId h hL k)
  · intro hEb f hf
    obtain ⟨p, hp, rfl⟩ := hf
    have hp' : p ∈ pairsOf rf := hp
    rw [pairsOf_eq h hL] at hp'
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hp'
    subst hqp
    refine ⟨eqv h q.2, Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩⟩
    show eqv h q.2 ∈ (mkC rf 0).Ebar
    rw [Eb0 h, Finset.mem_map_equiv]
    simpa using hEb q hq

end coded2

end ICFP

end


open IdentifyControl IdentifyControl.RawEncoding

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Digraph V E) (s t : V) (L : List (E × E)) (Eb : E → Bool) (ι : V → ℕ) (enum : List E)
    (rf : RFP) (h : RepAt G s t L Eb ι enum rf) (hst : s ≠ t) (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) :
    ((∃ S : Finset (Fin (mkFPId rf k).G.arcs.length), S.card ≤ (mkFPId rf k).k ∧
        IsIdentifying ((mkFPId rf k).G.toDigraph.XvalidPath (mkFPId rf k).s (mkFPId rf k).t
          (mkFPId rf k).pairs) (S ∪ (mkFPId rf k).Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧
        IsIdentifying (G.XvalidPath s t (ThreeCopies.FpL L))
          (S ∪ Finset.univ.filter (fun e => Eb e = true)))) ∧
    (G.IsDAG → (mkFPId rf k).G.toDigraph.IsDAG) ∧
    ((∀ e, ∃ P, G.IsValidPath s t (ThreeCopies.FpL L) P ∧ e ∈ P) →
      ∀ e, ∃ P, (mkFPId rf k).G.toDigraph.IsValidPath (mkFPId rf k).s (mkFPId rf k).t
        (mkFPId rf k).pairs P ∧ e ∈ P) ∧
    ((∀ p ∈ L, Eb p.2 = true) →
      ∀ f ∈ (mkFPId rf k).pairs, (f ∩ (mkFPId rf k).Ebar).Nonempty) :=
  ICFP.fpid_C h hst hL k
