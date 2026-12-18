-- Prove2me | solution 1 for IdentifyControl.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:31:26.595954+00:00
-- url     : https://prove2.me/submissions/7f22b935-5490-4c1a-8acf-441825f7499a

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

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

-- ===== Solutions/IC46B.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl

namespace IC46

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- an arc on some `s`-`t` walk -/
def Good (s t : V) (e : E) : Prop := Reach G s (G.tail e) ∧ Reach G (G.head e) t

lemma path_good {s t : V} {P : Finset E} (h : G.IsPath s t P) {e : E} (he : e ∈ P) :
    Good G s t e := by
  obtain ⟨l, hl, rfl⟩ := IsPath.walk G h
  exact hl.reach_of_mem G (List.mem_toFinset.1 he)

/-- net inflow -/
noncomputable def bal (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, (if G.head e = v then x e else 0) - ∑ e, (if G.tail e = v then x e else 0)

lemma mem_Xflow_iff {s t : V} {x : E → ℝ} :
    x ∈ G.Xflow s t ↔ (∀ e, 0 ≤ x e) ∧
      ∀ v, bal G x v = (if v = t then 1 else 0) - (if v = s then 1 else 0) := by
  classical
  unfold Digraph.Xflow bal
  simp only [Set.mem_setOf_eq, Finset.sum_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v
    convert this using 3 <;> (try congr 1)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v
    convert this using 3 <;> (try congr 1)

lemma exists_pos_of_sum_pos' {f : E → ℝ} (h : 0 < ∑ e, f e) : ∃ e, 0 < f e := by
  by_contra hc
  push Not at hc
  have : ∑ e, f e ≤ 0 := Finset.sum_nonpos (fun e _ => hc e)
  linarith

lemma psi_le_card (v : V) : psi G v ≤ Fintype.card V := by
  classical
  unfold psi
  exact (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

lemma reach_last_arc {u w : V} (h : Reach G u w) (hne : u ≠ w) :
    ∃ a, G.head a = w ∧ Reach G u (G.tail a) := by
  obtain ⟨l, hl⟩ := h
  have hl0 : l ≠ [] := by rintro rfl; exact hne hl
  refine ⟨l.getLast hl0, hl.last G hl0, (hl.reach_of_mem G (List.getLast_mem hl0)).1⟩

section flows
variable (hG : G.IsDAG) {s t : V}
include hG

lemma flow_back {x : E → ℝ} (hx : x ∈ G.Xflow s t) :
    ∀ n, ∀ u, psi G u = n → (∃ e, G.tail e = u ∧ 0 < x e) → Reach G s u := by
  rw [mem_Xflow_iff] at hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu ⟨e0, he0, hpos⟩
  by_cases hus : u = s
  · subst hus; exact Reach.refl G _
  have hb := hx.2 u
  simp only [hus, if_false, sub_zero] at hb
  have hout : x e0 ≤ ∑ e, (if G.tail e = u then x e else 0) := by
    have := Finset.single_le_sum (f := fun e => if G.tail e = u then x e else 0)
      (fun e _ => by split_ifs <;> simp [hx.1 e]) (Finset.mem_univ e0)
    simpa [he0] using this
  have hin : 0 < ∑ e, (if G.head e = u then x e else 0) := by
    unfold bal at hb
    have : (0:ℝ) ≤ if u = t then 1 else 0 := by split_ifs <;> norm_num
    linarith
  obtain ⟨e1, he1⟩ := exists_pos_of_sum_pos' hin
  have hh : G.head e1 = u := by by_contra hc; simp [hc] at he1
  have hx1 : 0 < x e1 := by simpa [hh] using he1
  have hlt : psi G (G.tail e1) < n := by rw [← hu, ← hh]; exact psi_lt_arc G hG e1
  have := ih _ hlt (G.tail e1) rfl ⟨e1, rfl, hx1⟩
  rw [← hh]; exact this.trans G (Reach.arc G e1)

lemma flow_fwd {x : E → ℝ} (hx : x ∈ G.Xflow s t) :
    ∀ n, ∀ w, Fintype.card V - psi G w = n → (∃ e, G.head e = w ∧ 0 < x e) → Reach G w t := by
  rw [mem_Xflow_iff] at hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw ⟨e0, he0, hpos⟩
  by_cases hwt : w = t
  · subst hwt; exact Reach.refl G _
  have hb := hx.2 w
  simp only [hwt, if_false, zero_sub] at hb
  have hin : x e0 ≤ ∑ e, (if G.head e = w then x e else 0) := by
    have := Finset.single_le_sum (f := fun e => if G.head e = w then x e else 0)
      (fun e _ => by split_ifs <;> simp [hx.1 e]) (Finset.mem_univ e0)
    simpa [he0] using this
  have hout : 0 < ∑ e, (if G.tail e = w then x e else 0) := by
    unfold bal at hb
    have : (0:ℝ) ≤ if w = s then 1 else 0 := by split_ifs <;> norm_num
    linarith
  obtain ⟨e1, he1⟩ := exists_pos_of_sum_pos' hout
  have hh : G.tail e1 = w := by by_contra hc; simp [hc] at he1
  have hx1 : 0 < x e1 := by simpa [hh] using he1
  have hlt0 : psi G w < psi G (G.head e1) := by rw [← hh]; exact psi_lt_arc G hG e1
  have hle := psi_le_card G (G.head e1)
  have hlt : Fintype.card V - psi G (G.head e1) < n := by omega
  have := ih _ hlt (G.head e1) rfl ⟨e1, rfl, hx1⟩
  rw [← hh]; exact (Reach.arc G e1).trans G this

lemma flow_good {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) : Good G s t e :=
  ⟨flow_back G hG hx _ _ rfl ⟨e, rfl, he⟩, flow_fwd G hG hx _ _ rfl ⟨e, rfl, he⟩⟩

lemma flow_zero_of_not_good {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : ¬ Good G s t e) :
    x e = 0 := by
  have h0 := ((mem_Xflow_iff G).1 hx).1 e
  by_contra hne
  exact he (flow_good G hG hx (lt_of_le_of_ne h0 (Ne.symm hne)))

end flows

/-- A set of "parent" arcs: good arcs, at most one into each vertex, covering every head of a
good arc. -/
structure IsParentSet (s t : V) (T : Finset E) : Prop where
  good : ∀ e ∈ T, Good G s t e
  uniq : ∀ e ∈ T, ∀ e' ∈ T, G.head e = G.head e' → e = e'
  cover : ∀ e, Good G s t e → ∃ e' ∈ T, G.head e' = G.head e

lemma exists_parentSet (s t : V) : ∃ T, IsParentSet G s t T := by
  classical
  let idx := Fintype.equivFin E
  refine ⟨Finset.univ.filter (fun e => Good G s t e ∧
    ∀ e', Good G s t e' → G.head e' = G.head e → idx e ≤ idx e'), ?_, ?_, ?_⟩
  · intro e he; exact (Finset.mem_filter.1 he).2.1
  · intro e he e' he' hh
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 he').2
    have a := h1.2 e' h2.1 hh.symm
    have b := h2.2 e h1.1 hh
    exact idx.injective (le_antisymm a b)
  · intro e he
    obtain ⟨e', he', hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun e' => Good G s t e' ∧ G.head e' = G.head e)) idx
      ⟨e, by simp [he]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    refine ⟨e', ?_, he'.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨he'.1, fun e'' hg hh => hmin e'' ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hg, hh.trans he'.2⟩

/-- good arcs outside `T` -/
noncomputable def Fset (s t : V) (T : Finset E) : Finset E := by
  classical exact Finset.univ.filter (fun e => Good G s t e ∧ e ∉ T)

lemma mem_Fset {s t : V} {T : Finset E} {e : E} : e ∈ Fset G s t T ↔ Good G s t e ∧ e ∉ T := by
  classical
  unfold Fset; simp

/-- The good arcs outside a parent set identify unit flows. -/
lemma flow_identifying (hG : G.IsDAG) {s t : V} {T : Finset E} (hT : IsParentSet G s t T) :
    IsIdentifying (G.Xflow s t) (Fset G s t T) := by
  classical
  intro x hx x' hx' hne
  by_contra hcon
  push Not at hcon
  apply hne
  have hagree : ∀ e, e ∉ T → x e = x' e := by
    intro e heT
    by_cases hg : Good G s t e
    · exact hcon e ((mem_Fset G).2 ⟨hg, heT⟩)
    · rw [flow_zero_of_not_good G hG hx hg, flow_zero_of_not_good G hG hx' hg]
  have hbal : ∀ v, bal G x v = bal G x' v := by
    intro v; rw [((mem_Xflow_iff G).1 hx).2 v, ((mem_Xflow_iff G).1 hx').2 v]
  have key : ∀ n, ∀ e ∈ T, Fintype.card V - psi G (G.head e) = n → x e = x' e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro e he hn
    have hb := hbal (G.head e)
    unfold bal at hb
    have hin : ∀ y : E → ℝ, (∀ g, g ∉ T → x g = x' g) →
        ∑ g, (if G.head g = G.head e then x g else 0) -
          ∑ g, (if G.head g = G.head e then x' g else 0) = x e - x' e := by
      intro y _
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single e]
      · simp
      · intro g _ hge
        by_cases hh : G.head g = G.head e
        · have hgT : g ∉ T := fun hgT => hge (hT.uniq g hgT e he hh)
          simp [hh, hagree g hgT]
        · simp [hh]
      · simp
    have hout : ∑ g, (if G.tail g = G.head e then x g else 0) =
        ∑ g, (if G.tail g = G.head e then x' g else 0) := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hh : G.tail g = G.head e
      · simp only [hh, if_true]
        by_cases hgT : g ∈ T
        · have hlt0 : psi G (G.head e) < psi G (G.head g) := by
            rw [← hh]; exact psi_lt_arc G hG g
          have hle := psi_le_card G (G.head g)
          exact ih _ (by omega) g hgT rfl
        · exact hagree g hgT
      · simp [hh]
    have := hin x hagree
    linarith
  funext e
  by_cases heT : e ∈ T
  · exact key _ e heT rfl
  · exact hagree e heT

end IC46

end

-- ===== Solutions/IC41a.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 1: arcs carrying flow lie on an `s`-`t`-path or a directed cycle -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- incidence coefficient -/
noncomputable def coef (e : E) (v : V) : ℝ :=
  (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

lemma bal_eq_sum (x : E → ℝ) (v : V) : bal G x v = ∑ e, x e * coef G e v := by
  unfold bal coef
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

lemma walk_coef_sum {u w : V} {l : List E} (h : IsWalk G u w l) (v : V) :
    (l.map (fun e => coef G e v)).sum = (if v = w then 1 else 0) - (if v = u then 1 else 0) := by
  induction l generalizing u with
  | nil => simp only [isWalk_nil] at h; subst h; simp
  | cons a l ih =>
    rw [isWalk_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    unfold coef
    rw [← h.1]
    simp only [show (G.head a = v) ↔ (v = G.head a) from eq_comm,
      show (G.tail a = v) ↔ (v = G.tail a) from eq_comm]
    ring

/-! ### Walks -/

lemma verts_cons (v : V) (a : E) (l : List E) : verts G v (a :: l) = v :: verts G (G.head a) l := by
  simp [verts]

lemma walk_drop : ∀ {v w : V} {l : List E}, IsWalk G v w l → ∀ (k : ℕ) (x : V),
    (verts G v l)[k]? = some x → IsWalk G x w (l.drop k) ∧ verts G x (l.drop k) = (verts G v l).drop k
  | v, w, [], h, k, x, hx => by
    simp only [verts, List.map_nil] at hx
    cases k with
    | zero => simp at hx; subst hx; exact ⟨h, by simp [verts]⟩
    | succ k => simp at hx
  | v, w, a :: l, h, k, x, hx => by
    rw [verts_cons] at hx ⊢
    cases k with
    | zero => simp at hx; subst hx; exact ⟨h, by simp [verts]⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simpa using walk_drop h.2 k x hx

lemma walk_take : ∀ {v w : V} {l : List E}, IsWalk G v w l → ∀ (k : ℕ) (x : V),
    (verts G v l)[k]? = some x → IsWalk G v x (l.take k)
  | v, w, [], h, k, x, hx => by
    simp only [verts, List.map_nil] at hx
    cases k with
    | zero => simp at hx; subst hx; simp
    | succ k => simp at hx
  | v, w, a :: l, h, k, x, hx => by
    rw [verts_cons] at hx
    cases k with
    | zero => simp at hx; subst hx; simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at hx
      simp only [List.take_succ_cons, isWalk_cons]
      exact ⟨h.1, walk_take h.2 k x hx⟩

lemma shortcut : ∀ {u w : V} {l : List E}, IsWalk G u w l →
    ∃ l', IsWalk G u w l' ∧ (verts G u l').Nodup ∧ ∀ a ∈ l', a ∈ l
  | u, w, [], h => ⟨[], h, by simp [verts], by simp⟩
  | u, w, a :: l, h => by
    rw [isWalk_cons] at h
    obtain ⟨l1, h1, hn1, hs1⟩ := shortcut h.2
    by_cases hu : u ∈ verts G (G.head a) l1
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hu
      obtain ⟨hw, hv⟩ := walk_drop G h1 k u hk
      refine ⟨l1.drop k, hw, ?_, ?_⟩
      · rw [hv]; exact hn1.sublist (List.drop_sublist _ _)
      · intro b hb; exact List.mem_cons_of_mem _ (hs1 b (List.mem_of_mem_drop hb))
    · refine ⟨a :: l1, ⟨h.1, h1⟩, ?_, ?_⟩
      · rw [verts_cons]; exact List.nodup_cons.2 ⟨hu, hn1⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs1 b hb)

lemma isPath_of_nodup {u w : V} {l : List E} (h : IsWalk G u w l) (hnd : (verts G u l).Nodup) :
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

lemma tails_eq : ∀ {v w : V} {l : List E}, IsWalk G v w l → l.map G.tail = (verts G v l).dropLast
  | v, w, [], _ => by simp [verts]
  | v, w, a :: l, h => by
    rw [isWalk_cons] at h
    rw [verts_cons, List.map_cons, tails_eq h.2, h.1]
    rw [List.dropLast_cons_of_ne_nil (by simp [verts])]

lemma verts_getLast : ∀ {v w : V} {l : List E} (h : IsWalk G v w l),
    (verts G v l).getLast (by simp [verts]) = w
  | v, w, [], h => by simpa [verts] using h
  | v, w, a :: l, h => by
    rw [isWalk_cons] at h
    simp only [verts_cons]
    rw [List.getLast_cons (by simp [verts])]
    exact verts_getLast h.2

lemma cycle_of_walk {e : E} {l : List E} (h : IsWalk G (G.head e) (G.tail e) l)
    (hnd : (verts G (G.head e) l).Nodup) : G.IsDirectedCycle (e :: l).toFinset := by
  apply cycle_of_closed_nodup G (u := G.tail e) (l := e :: l) ((isWalk_cons G).2 ⟨rfl, h⟩) (by simp)
  rw [List.map_cons, tails_eq G h]
  refine List.nodup_cons.2 ⟨?_, hnd.sublist (List.dropLast_sublist _)⟩
  intro hm
  have hsplit := List.dropLast_append_getLast (l := verts G (G.head e) l) (by simp [verts])
  rw [verts_getLast G h] at hsplit
  have := hnd
  rw [← hsplit] at this
  exact (List.nodup_append.1 this).2.2 _ hm _ (List.mem_singleton_self _) rfl

/-! ### Positive reachability -/

/-- `w` is reachable from `u` along arcs carrying positive flow -/
def PR (x : E → ℝ) (u w : V) : Prop := ∃ l, IsWalk G u w l ∧ ∀ a ∈ l, 0 < x a

lemma PR.refl (x : E → ℝ) (u : V) : PR G x u u := ⟨[], rfl, by simp⟩

lemma PR.trans {x : E → ℝ} {u v w : V} (h1 : PR G x u v) (h2 : PR G x v w) : PR G x u w := by
  obtain ⟨l1, w1, p1⟩ := h1; obtain ⟨l2, w2, p2⟩ := h2
  refine ⟨l1 ++ l2, w1.append G w2, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact p1 a ha
  · exact p2 a ha

lemma PR.arc {x : E → ℝ} {a : E} (ha : 0 < x a) : PR G x (G.tail a) (G.head a) :=
  ⟨[a], isWalk_single G, by simpa using ha⟩

lemma sum_bal_set (x : E → ℝ) (R : Finset V) :
    ∑ v ∈ R, bal G x v =
      ∑ e, x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) := by
  simp_rw [bal_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  congr 1
  unfold coef
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

lemma sum_rhs (s t : V) (R : Finset V) :
    ∑ v ∈ R, ((if v = t then (1 : ℝ) else 0) - (if v = s then 1 else 0)) =
      (if t ∈ R then 1 else 0) - (if s ∈ R then 1 else 0) := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

variable {G}

lemma flow_fwd {s t : V} {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) :
    PR G x (G.head e) t ∨ PR G x (G.head e) (G.tail e) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨ht, hte⟩ := hc
  rw [mem_Xflow_iff] at hx
  let R : Finset V := Finset.univ.filter (fun v => PR G x (G.head e) v)
  have hsum := sum_bal_set G x R
  rw [Finset.sum_congr rfl (fun v _ => hx.2 v), sum_rhs] at hsum
  have htR : t ∉ R := by simp [R, ht]
  have hterm : ∀ a, 0 ≤ x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) := by
    intro a
    by_cases h1 : G.tail a ∈ R
    · by_cases h2 : G.head a ∈ R
      · simp [h1, h2]
      · have hx0 : x a = 0 := by
          by_contra hne
          have hpos : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm hne)
          apply h2
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
          exact h1.trans G (PR.arc G hpos)
        simp [hx0]
    · by_cases h2 : G.head a ∈ R
      · simp [h1, h2, hx.1 a]
      · simp [h1, h2]
  have he' : 0 < x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) := by
    have h1 : G.head e ∈ R := by simp [R, PR.refl]
    have h2 : G.tail e ∉ R := by simp [R, hte]
    simp [h1, h2, he]
  have hpos : 0 < ∑ a, x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) :=
    lt_of_lt_of_le he' (Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ e))
  rw [← hsum] at hpos
  simp only [htR, if_false] at hpos
  split_ifs at hpos <;> linarith

lemma flow_bwd {s t : V} {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) :
    PR G x s (G.tail e) ∨ PR G x (G.head e) (G.tail e) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨hs, hte⟩ := hc
  rw [mem_Xflow_iff] at hx
  let R : Finset V := Finset.univ.filter (fun v => PR G x v (G.tail e))
  have hsum := sum_bal_set G x R
  rw [Finset.sum_congr rfl (fun v _ => hx.2 v), sum_rhs] at hsum
  have hsR : s ∉ R := by simp [R, hs]
  have hterm : ∀ a, x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) ≤ 0 := by
    intro a
    by_cases h2 : G.head a ∈ R
    · by_cases h1 : G.tail a ∈ R
      · simp [h1, h2]
      · have hx0 : x a = 0 := by
          by_contra hne
          have hpos : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm hne)
          apply h1
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
          exact (PR.arc G hpos).trans G h2
        simp [hx0]
    · by_cases h1 : G.tail a ∈ R
      · simp [h1, h2, hx.1 a]
      · simp [h1, h2]
  have he' : x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) < 0 := by
    have h1 : G.tail e ∈ R := by simp [R, PR.refl]
    have h2 : G.head e ∉ R := by simp [R, hte]
    simp [h1, h2, he]
  have hneg : ∑ a, x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) < 0 := by
    calc _ ≤ x e * ((if G.head e ∈ R then 1 else 0) - (if G.tail e ∈ R then 1 else 0)) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
          have : ∑ a ∈ Finset.univ.erase e,
              x a * ((if G.head a ∈ R then 1 else 0) - (if G.tail a ∈ R then 1 else 0)) ≤ 0 :=
            Finset.sum_nonpos (fun a _ => hterm a)
          linarith
      _ < 0 := he'
  rw [← hsum] at hneg
  simp only [hsR, if_false] at hneg
  split_ifs at hneg <;> linarith

/-- **Flow support.** An arc carrying positive flow in a unit `s`-`t`-flow lies on an
`s`-`t`-path or on a directed cycle. -/
theorem flow_mem {s t : V} {x : E → ℝ} (hx : x ∈ G.Xflow s t) {e : E} (he : 0 < x e) :
    e ∈ G.arcsOnPathOrCycle s t := by
  by_cases hc : PR G x (G.head e) (G.tail e)
  · obtain ⟨l, hl, -⟩ := hc
    obtain ⟨l', hl', hnd, -⟩ := shortcut G hl
    exact Or.inr ⟨_, cycle_of_walk G hl' hnd, by simp⟩
  · have h1 := (flow_fwd hx he).resolve_right hc
    have h2 := (flow_bwd hx he).resolve_right hc
    obtain ⟨l2, w2, p2⟩ := h1
    obtain ⟨l1, w1, p1⟩ := h2
    obtain ⟨m2, w2', n2, s2⟩ := shortcut G w2
    obtain ⟨m1, w1', n1, s1⟩ := shortcut G w1
    have hdisj : ∀ z, z ∈ verts G s m1 → z ∉ verts G (G.head e) m2 := by
      intro z hz1 hz2
      apply hc
      obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 hz1
      obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 hz2
      have a1 := (walk_drop G w1' k1 z hk1).1
      have a2 := walk_take G w2' k2 z hk2
      refine PR.trans G ⟨_, a2, fun a ha => p2 a (s2 a (List.mem_of_mem_take ha))⟩
        ⟨_, a1, fun a ha => p1 a (s1 a (List.mem_of_mem_drop ha))⟩
    have hw : IsWalk G s t (m1 ++ e :: m2) := w1'.append G ((isWalk_cons G).2 ⟨rfl, w2'⟩)
    have hv : verts G s (m1 ++ e :: m2) = verts G s m1 ++ verts G (G.head e) m2 := by
      simp [verts]
    have hnd : (verts G s (m1 ++ e :: m2)).Nodup := by
      rw [hv, List.nodup_append]
      exact ⟨n1, n2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    exact Or.inl ⟨_, isPath_of_nodup G hw hnd, by simp⟩

end IC41

end

-- ===== Solutions/IC41b.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 2: a circulation supported on a forest vanishes -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

/-- `a` joins `x` and `y` in either orientation -/
def Joins (a : E) (x y : V) : Prop :=
  (G.tail a = x ∧ G.head a = y) ∨ (G.tail a = y ∧ G.head a = x)

lemma Joins.symm {a : E} {x y : V} (h : Joins G a x y) : Joins G a y x := Or.symm h

/-- an undirected path `v₀ — v₁ — ⋯ — v_m` along arcs of `F` -/
def UP (F : Set E) (m : ℕ) (v : Fin (m + 1) → V) (a : Fin m → E) : Prop :=
  Function.Injective v ∧ (∀ i, a i ∈ F) ∧ ∀ i : Fin m, Joins G (a i) (v i.castSucc) (v i.succ)

variable {G}

lemma joins_eq {a : E} {x y x' y' : V} (h : Joins G a x y) (h' : Joins G a x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  unfold Joins at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

lemma UP.a_inj {F : Set E} {m : ℕ} {v : Fin (m + 1) → V} {a : Fin m → E} (h : UP G F m v a) :
    Function.Injective a := by
  intro i j hij
  have hi := h.2.2 i
  have hj := h.2.2 j
  rw [hij] at hi
  rcases joins_eq hi hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (h.1 h1))
  · have e1 := congrArg Fin.val (h.1 h1)
    have e2 := congrArg Fin.val (h.1 h2)
    simp at e1 e2
    omega

lemma not_loop_of_noCycle {F : Set E} (hF : ¬ G.HasUndirectedCycle F) {c : E} (hc : c ∈ F) :
    G.tail c ≠ G.head c := by
  intro hl
  apply hF
  refine ⟨0, fun _ => G.tail c, fun _ => c, fun i j _ => Fin.ext (by have := i.2; have := j.2; omega),
    fun i j _ => Fin.ext (by have := i.2; have := j.2; omega), fun _ => hc, fun i => Or.inl ⟨rfl, hl.symm⟩⟩

/-- closing an undirected path into an undirected cycle -/
lemma cycle_close {F : Set E} {n : ℕ} {v : Fin (n + 1) → V} {a : Fin n → E} (hup : UP G F n v a)
    (j : ℕ) (hjn : j ≤ n) (hj1 : 1 ≤ j) (c : E) (hc : c ∈ F)
    (hcj : Joins G c (v ⟨j, by omega⟩) (v 0)) (hca : ∀ i : Fin n, i.val < j → a i ≠ c) :
    G.HasUndirectedCycle F := by
  refine ⟨j, fun i => v ⟨i.val, by omega⟩,
    fun i => if h : i.val < j then a ⟨i.val, by omega⟩ else c, ?_, ?_, ?_, ?_⟩
  · intro i i' hii
    have := hup.1 hii
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  · intro i i' hii
    simp only at hii
    split_ifs at hii with h1 h2 h2
    · have := hup.a_inj hii
      simp only [Fin.mk.injEq] at this
      exact Fin.ext this
    · exact absurd hii (hca _ h1)
    · exact absurd hii.symm (hca _ h2)
    · exact Fin.ext (by omega)
  · intro i
    simp only
    split_ifs
    · exact hup.2.1 _
    · exact hc
  · intro i
    simp only
    split_ifs with h
    · have hv : ((i + 1 : Fin (j + 1)) : ℕ) = i.val + 1 := by
        rw [Fin.val_add_one_of_lt']; omega
      have := hup.2.2 ⟨i.val, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at this
      have e : (⟨(i + 1 : Fin (j + 1)).val, by omega⟩ : Fin (n + 1)) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext hv
      rw [e]
      exact this
    · have hi : i.val = j := by omega
      have hv : ((i + 1 : Fin (j + 1)) : ℕ) = 0 := by
        rw [Fin.val_add_one]; split_ifs with hh
        · rfl
        · exfalso; apply hh; ext; simp [hi]
      have e1 : (⟨(i + 1 : Fin (j + 1)).val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hv
      have e2 : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext hi
      rw [e1, e2]
      exact hcj

/-- **Leaf lemma.** If `F` contains no undirected cycle and `a₀ ∈ F`, some node is incident to
exactly one arc `b ∈ F`, and `b` is not a loop. -/
theorem forest_leaf (F : Set E) (hF : ¬ G.HasUndirectedCycle F) (a0 : E) (ha0 : a0 ∈ F) :
    ∃ (v0 : V) (b : E), b ∈ F ∧ (G.tail b = v0 ∨ G.head b = v0) ∧ G.tail b ≠ G.head b ∧
      ∀ c ∈ F, (G.tail c = v0 ∨ G.head c = v0) → c = b := by
  classical
  have hnl := not_loop_of_noCycle hF ha0
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ v a, UP G F k v a
  have hP1 : P 1 := by
    refine ⟨le_refl _, ![G.tail a0, G.head a0], ![a0], ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · intro i; fin_cases i; simpa using ha0
    · intro i; fin_cases i; left; simp
  have hbound : ∀ k, P k → k + 1 ≤ Fintype.card V := by
    rintro k ⟨-, v, a, hup⟩
    have := Fintype.card_le_of_injective v hup.1
    simpa using this
  have hPK : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (m := 1) (by have := hbound 1 hP1; omega) hP1
  have hmax : ∀ k, P k → k ≤ Nat.findGreatest P (Fintype.card V) :=
    fun k hk => Nat.le_findGreatest (by have := hbound k hk; omega) hk
  generalize Nat.findGreatest P (Fintype.card V) = K at hPK hmax
  obtain ⟨hK1, v, a, hup⟩ := hPK
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hb := hup.2.2 0
  simp only [Fin.castSucc_zero] at hb
  have hv01 : v 0 ≠ v (Fin.succ 0) := by
    intro h; have := hup.1 h; simp [Fin.ext_iff] at this
  refine ⟨v 0, a 0, hup.2.1 0, ?_, ?_, ?_⟩
  · rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · intro hl
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv01 (h1 ▸ h2 ▸ hl)
    · exact hv01 (h2 ▸ h1 ▸ hl.symm)
  · intro c hc hinc
    by_contra hcb
    -- the other endpoint of `c`
    obtain ⟨w, hjoin⟩ : ∃ w, Joins G c (v 0) w := by
      rcases hinc with h | h
      · exact ⟨G.head c, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨G.tail c, Or.inr ⟨rfl, h⟩⟩
    have hcl := not_loop_of_noCycle hF hc
    have hw0 : w ≠ v 0 := by
      intro hw
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcl (h1.trans (hw ▸ h2.symm))
      · exact hcl (h1.trans (hw ▸ h2.symm))
    by_cases hwr : w ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hwr
      have hj0 : j ≠ 0 := fun h => hw0 (h ▸ rfl)
      have hj1 : 1 ≤ j.val := by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · exact absurd (Fin.ext h) hj0
        · exact h
      apply hF
      refine cycle_close hup j.val (by omega) hj1 c hc ?_ ?_
      · simpa using hjoin.symm
      · intro i hi heq
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · exact hcb (by rw [← heq]; congr 1; exact Fin.ext h0)
        · -- `a i` does not touch `v 0`
          have hai := hup.2.2 i
          rw [heq] at hai
          rcases joins_eq hjoin hai with ⟨h1, -⟩ | ⟨h1, -⟩
          · have := congrArg Fin.val (hup.1 h1); simp at this; omega
          · have := congrArg Fin.val (hup.1 h1); simp at this
    · -- extend the path at the front
      have hext : P (n + 1 + 1) := by
        refine ⟨by omega, Fin.cons w v, Fin.cons c a, ?_, ?_, ?_⟩
        · exact Fin.cons_injective_iff.2 ⟨hwr, hup.1⟩
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hc
          · simpa using hup.2.1 i
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hjoin.symm
          · simpa using hup.2.2 i
      have := hmax _ hext
      omega

/-- **A circulation supported on a forest is zero.** -/
theorem circ_zero (d : E → ℝ) (hd : ∀ v, bal G d v = 0) (F : Set E)
    (hF : ¬ G.HasUndirectedCycle F) (hsupp : ∀ e, d e ≠ 0 → e ∈ F) : d = 0 := by
  classical
  by_contra hne
  obtain ⟨e0, he0⟩ : ∃ e, d e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  let F' : Set E := {e | d e ≠ 0}
  have hF' : ¬ G.HasUndirectedCycle F' := by
    rintro ⟨m, v, a, hv, ha, hmem, hj⟩
    exact hF ⟨m, v, a, hv, ha, fun i => hsupp _ (hmem i), hj⟩
  obtain ⟨v0, b, hb, hinc, hnl, huniq⟩ := forest_leaf F' hF' e0 he0
  have hbal := hd v0
  rw [bal_eq_sum] at hbal
  rw [Finset.sum_eq_single b] at hbal
  · have hcoef : coef G b v0 ≠ 0 := by
      unfold coef
      rcases hinc with h | h
      · have : G.head b ≠ v0 := fun h' => hnl (h.trans h'.symm)
        simp [h, this]
      · have : G.tail b ≠ v0 := fun h' => hnl (h'.trans h.symm)
        simp [h, this]
    exact mul_ne_zero hb hcoef hbal
  · intro c _ hcb
    by_cases hc : d c = 0
    · simp [hc]
    · have hni : ¬ (G.tail c = v0 ∨ G.head c = v0) := fun h => hcb (huniq c hc h)
      push Not at hni
      unfold coef
      simp [hni.1, hni.2]
  · simp

end IC41

end

-- ===== Solutions/IC41c.lean =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IdentifyControl IC46

/-! # Theorem 4.1, part 3: the characterization -/

namespace IC41

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Digraph V E)

lemma bal_add (x y : E → ℝ) (v : V) : bal G (fun e => x e + y e) v = bal G x v + bal G y v := by
  simp only [bal_eq_sum, add_mul, Finset.sum_add_distrib]

lemma bal_sub (x y : E → ℝ) (v : V) : bal G (fun e => x e - y e) v = bal G x v - bal G y v := by
  simp only [bal_eq_sum, sub_mul, Finset.sum_sub_distrib]

lemma bal_comb {n : ℕ} (c c' : ℝ) (y : Fin n → E → ℝ) (d : E → ℝ) (v : V) :
    bal G (fun e => c * (∑ i, y i e) + c' * d e) v = c * ∑ i, bal G (y i) v + c' * bal G d v := by
  simp only [bal_eq_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  exact Finset.sum_comm

lemma indicator_nonneg (P : Finset E) (e : E) : 0 ≤ Digraph.indicator P e := by
  unfold Digraph.indicator; split_ifs <;> norm_num

lemma indicator_of_mem {P : Finset E} {e : E} (h : e ∈ P) : Digraph.indicator P e = 1 := by
  simp [Digraph.indicator, h]

lemma bal_indicator (P : Finset E) (v : V) : bal G (Digraph.indicator P) v = ∑ e ∈ P, coef G e v := by
  have hP : P = Finset.univ.filter (· ∈ P) := by ext; simp
  rw [bal_eq_sum]
  conv_rhs => rw [hP, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ P
  · rw [indicator_of_mem he, if_pos he, one_mul]
  · rw [if_neg he]; simp [Digraph.indicator, he]

lemma bal_path {u w : V} {P : Finset E} (h : G.IsPath u w P) (z : V) :
    bal G (Digraph.indicator P) z = (if z = w then 1 else 0) - (if z = u then 1 else 0) := by
  obtain ⟨m, v, a, hv, hv0, hvl, ha, rfl⟩ := h
  have hainj : Function.Injective a := fun i j hij => by
    have := congrArg G.tail hij
    rw [(ha i).1, (ha j).1] at this
    exact Fin.castSucc_injective _ (hv this)
  rw [bal_indicator, Finset.sum_image (fun i _ j _ hij => hainj hij)]
  have hw := isWalk_ofFn G m v a ha
  rw [hv0, hvl] at hw
  have := walk_coef_sum G hw z
  simpa [List.map_ofFn, List.sum_ofFn] using this

lemma bal_cycle {C : Finset E} (h : G.IsDirectedCycle C) (z : V) : bal G (Digraph.indicator C) z = 0 := by
  obtain ⟨m, v, a, hv, ha, rfl⟩ := h
  have hainj : Function.Injective a := fun i j hij => by
    have := congrArg G.tail hij
    rw [(ha i).1, (ha j).1] at this
    exact hv this
  rw [bal_indicator, Finset.sum_image (fun i _ j _ hij => hainj hij)]
  have key : ∀ i, coef G (a i) z = (if v (i + 1) = z then 1 else 0) - (if v i = z then 1 else 0) := by
    intro i; unfold coef; rw [(ha i).1, (ha i).2]
  simp only [key, Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 1))) _ (fun i => if v i = z then (1 : ℝ) else 0) (fun _ => rfl)

lemma path_mem_Xflow {s t : V} {P : Finset E} (h : G.IsPath s t P) : Digraph.indicator P ∈ G.Xflow s t :=
  (mem_Xflow_iff G).2 ⟨indicator_nonneg P, bal_path G h⟩

/-- The signed incidence vector of an undirected cycle is a circulation. -/
lemma signed_circ {m : ℕ} {v : Fin (m + 1) → V} {a : Fin (m + 1) → E} (ha : Function.Injective a)
    (hj : ∀ i : Fin (m + 1), (G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)) ∨
        (G.tail (a i) = v (i + 1) ∧ G.head (a i) = v i)) :
    ∃ d : E → ℝ, (∀ z, bal G d z = 0) ∧ (∀ e, (∀ i, a i ≠ e) → d e = 0) ∧
      ∀ i, d (a i) = 1 ∨ d (a i) = -1 := by
  classical
  let σ : Fin (m + 1) → ℝ := fun i =>
    if G.tail (a i) = v i ∧ G.head (a i) = v (i + 1) then 1 else -1
  refine ⟨fun e => ∑ i, if a i = e then σ i else 0, ?_, ?_, ?_⟩
  · intro z
    rw [bal_eq_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have key : ∀ i, ∑ e, (if a i = e then σ i else 0) * coef G e z =
        (if v (i + 1) = z then 1 else 0) - (if v i = z then 1 else 0) := by
      intro i
      rw [Finset.sum_eq_single (a i)]
      · rw [if_pos rfl]
        by_cases hf : G.tail (a i) = v i ∧ G.head (a i) = v (i + 1)
        · simp only [σ, if_pos hf, one_mul]
          unfold coef; rw [hf.1, hf.2]
        · have hb := (hj i).resolve_left hf
          simp only [σ, if_neg hf]
          unfold coef; rw [hb.1, hb.2]; ring
      · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
      · simp
    simp only [key, Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 1))) _ (fun i => if v i = z then (1 : ℝ) else 0) (fun _ => rfl)
  · intro e he
    exact Finset.sum_eq_zero (fun i _ => if_neg (he i))
  · intro j
    simp only
    rw [Finset.sum_eq_single j (fun i _ hi => if_neg (fun h => hi (ha h))) (by simp), if_pos rfl]
    simp only [σ]
    split_ifs
    · left; rfl
    · right; rfl

/-- **Theorem 4.1** (arXiv:2602.16311v1). -/
theorem main (s t : V) (hst : ∃ P : Finset E, G.IsPath s t P) (S : Finset E) :
    IsIdentifying (G.Xflow s t) S ↔
      ¬ G.HasUndirectedCycle (G.arcsOnPathOrCycle s t \ (S : Set E)) := by
  classical
  constructor
  · rintro hid ⟨m, v, a, hv, ha, hmem, hj⟩
    obtain ⟨P0, hP0⟩ := hst
    have hy : ∀ i, ∃ y ∈ G.Xflow s t, (∀ e, 0 ≤ y e) ∧ 1 ≤ y (a i) := by
      intro i
      obtain ⟨hE', -⟩ := hmem i
      rcases hE' with ⟨P, hP, hiP⟩ | ⟨C, hC, hiC⟩
      · exact ⟨Digraph.indicator P, path_mem_Xflow G hP, indicator_nonneg P,
          (indicator_of_mem hiP).ge⟩
      · refine ⟨fun e => Digraph.indicator P0 e + Digraph.indicator C e, ?_, ?_, ?_⟩
        · refine (mem_Xflow_iff G).2 ⟨fun e => add_nonneg (indicator_nonneg _ _)
            (indicator_nonneg _ _), fun z => ?_⟩
          rw [bal_add, bal_path G hP0, bal_cycle G hC, add_zero]
        · intro e; exact add_nonneg (indicator_nonneg _ _) (indicator_nonneg _ _)
        · have := indicator_nonneg P0 (a i)
          simp only
          rw [indicator_of_mem hiC]; linarith
    choose y hyX hy0 hy1 using hy
    obtain ⟨d, hd0, hdout, hdin⟩ := signed_circ G ha hj
    have hdle : ∀ e, |d e| ≤ ∑ i, y i e := by
      intro e
      by_cases hex : ∃ j, a j = e
      · obtain ⟨j, rfl⟩ := hex
        have h1 : |d (a j)| = 1 := by rcases hdin j with h | h <;> rw [h] <;> norm_num
        rw [h1]
        exact (hy1 j).trans (Finset.single_le_sum (fun i _ => hy0 i (a j)) (Finset.mem_univ j))
      · push Not at hex
        rw [hdout e hex, abs_zero]
        exact Finset.sum_nonneg (fun i _ => hy0 i e)
    set c : ℝ := 1 / (m + 1) with hc
    have hcpos : 0 < c := by rw [hc]; positivity
    have pert : ∀ c' : ℝ, |c'| = c → (fun e => c * (∑ i, y i e) + c' * d e) ∈ G.Xflow s t := by
      intro c' hc'
      refine (mem_Xflow_iff G).2 ⟨fun e => ?_, fun z => ?_⟩
      · have h1 : |c' * d e| ≤ c * ∑ i, y i e := by
          rw [abs_mul, hc']; exact mul_le_mul_of_nonneg_left (hdle e) hcpos.le
        have := neg_abs_le (c' * d e)
        linarith
      · rw [bal_comb, hd0, mul_zero, add_zero]
        simp only [fun i => ((mem_Xflow_iff G).1 (hyX i)).2 z, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [hc]; push_cast; field_simp
    have hx1 := pert c (abs_of_pos hcpos)
    have hx2 := pert (-c) (by rw [abs_neg, abs_of_pos hcpos])
    have hne : (fun e => c * (∑ i, y i e) + c * d e) ≠ (fun e => c * (∑ i, y i e) + (-c) * d e) := by
      intro h
      have : c * (∑ i, y i (a 0)) + c * d (a 0) = c * (∑ i, y i (a 0)) + (-c) * d (a 0) :=
        congrFun h (a 0)
      have h2 : c * d (a 0) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hcpos.ne' h3
      · rcases hdin 0 with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
    obtain ⟨e, heS, hne'⟩ := hid _ hx1 _ hx2 hne
    apply hne'
    have : d e = 0 := hdout e (fun i hi => (hmem i).2 (by rw [hi]; exact heS))
    simp [this]
  · intro hF x hx x' hx' hne
    by_contra hall
    push Not at hall
    apply hne
    have hx1 := (mem_Xflow_iff G).1 hx
    have hx2 := (mem_Xflow_iff G).1 hx'
    have hz := circ_zero (fun e => x e - x' e)
      (fun z => by rw [bal_sub, hx1.2, hx2.2, sub_self]) _ hF (fun e he => ?_)
    · funext e
      have := congrFun hz e
      simp only [Pi.zero_apply] at this
      linarith
    · refine ⟨?_, fun heS => he (by rw [hall e heS, sub_self])⟩
      have hne' : x e ≠ x' e := fun h => he (by rw [h, sub_self])
      rcases lt_or_gt_of_ne hne' with h | h
      · exact flow_mem hx' (lt_of_le_of_lt (hx1.1 e) h)
      · exact flow_mem hx (lt_of_le_of_lt (hx2.1 e) h)

end IC41

end


open IdentifyControl in
theorem solution {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Digraph V E) (s t : V) (hst : ∃ P : Finset E, G.IsPath s t P) (S : Finset E) :
    IsIdentifying (G.Xflow s t) S ↔
      ¬ G.HasUndirectedCycle (G.arcsOnPathOrCycle s t \ (S : Set E)) :=
  IC41.main G s t hst S
