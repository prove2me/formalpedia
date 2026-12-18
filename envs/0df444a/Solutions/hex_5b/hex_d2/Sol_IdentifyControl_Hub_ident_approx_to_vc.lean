-- Prove2me | solution 1 for IdentifyControl.Hub.ident_approx_to_vc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:41.160253+00:00
-- url     : https://prove2.me/submissions/b7cdcd64-e37c-4b81-a75d-d729e3daaf48

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Definitions.hex_96.hex_b9.Def_IdentifyControl_HubGadget
import Definitions.hex_9c.hex_69.Def_IdentifyControl_VertexCover
import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_f4.hex_a0.Thm_IdentifyControl_Hub_encoderH
import Theorems.hex_6d.hex_d3.Thm_IdentifyControl_Hub_decoderH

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

-- ===== Solutions/IC44H.lean =====
section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # The hub gadget: paths, lower bound and upper bound -/

namespace IdentifyControl.Hub

open ICT IC411 SetCoverThreshold.SetCover Finset

variable (N : ℕ) (I : SCInstance)

/-- `s` -/
def sN : Node I.n I.sets.length N (numL N I) := Sum.inl false
/-- `t` -/
def tN : Node I.n I.sets.length N (numL N I) := Sum.inl true

/-- `(s, u_{x,j})` -/
def aA (x : Fin I.n) (j : Fin N) : Arc N I := Sum.inl (x, j)
/-- `(u_{x,j}, v_{T,j,i})` -/
def aB (p : Inc I) (j : Fin N) (i : Fin (numL N I)) : Arc N I := Sum.inr (Sum.inl (p, j, i))
/-- `(v_{T,j,i}, w_i)` -/
def aC (T : Fin I.sets.length) (j : Fin N) (i : Fin (numL N I)) : Arc N I :=
  Sum.inr (Sum.inr (Sum.inl (T, j, i)))
/-- `(w_i, t)` -/
def aH (i : Fin (numL N I)) : Arc N I := Sum.inr (Sum.inr (Sum.inr i))

/-- path labels: an incidence `x ∈ T`, a block `j` and a copy `i` -/
abbrev PL : Type := Inc I × Fin N × Fin (numL N I)

/-- the arc set of the path `s → u_{x,j} → v_{T,j,i} → w_i → t` -/
def pa (y : PL N I) : Finset (Arc N I) :=
  {aA N I y.1.1.1 y.2.1, aB N I y.1 y.2.1 y.2.2, aC N I y.1.1.2 y.2.1 y.2.2, aH N I y.2.2}

variable {N I}

lemma mem_pa (a : Arc N I) (y : PL N I) :
    a ∈ pa N I y ↔ a = aA N I y.1.1.1 y.2.1 ∨ a = aB N I y.1 y.2.1 y.2.2 ∨
      a = aC N I y.1.1.2 y.2.1 y.2.2 ∨ a = aH N I y.2.2 := by
  simp [pa]

lemma pa_isPath (y : PL N I) : (hubG N I).IsPath (sN N I) (tN N I) (pa N I y) := by
  obtain ⟨p, j, i⟩ := y
  refine ⟨4, ![sN N I, Sum.inr (Sum.inl (p.1.1, j)), Sum.inr (Sum.inr (Sum.inl (p.1.2, j, i))),
    Sum.inr (Sum.inr (Sum.inr i)), tN N I],
    ![aA N I p.1.1 j, aB N I p j i, aC N I p.1.2 j i, aH N I i], ?_, rfl, rfl, ?_, ?_⟩
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [sN, tN]
  · intro k
    fin_cases k <;> exact ⟨rfl, rfl⟩
  · ext a
    simp only [pa, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp

lemma sN_ne_tN : sN N I ≠ tN N I := by simp [sN, tN]

lemma isPath_iff (P : Finset (Arc N I)) :
    (hubG N I).IsPath (sN N I) (tN N I) P ↔ ∃ y, P = pa N I y := by
  constructor
  · intro h
    have hL := loc_of_isPath (hubG N I) sN_ne_tN h
    obtain ⟨a, ha, has⟩ := hL.st
    rcases a with ⟨x, j⟩ | ⟨p, j, i⟩ | ⟨T, j, i⟩ | i
    rotate_left
    · exact absurd has (by simp [hubG, sN])
    · exact absurd has (by simp [hubG, sN])
    · exact absurd has (by simp [hubG, sN])
    obtain ⟨c1, hc1, hc1t⟩ := hL.succ _ ha (by simp [hubG, tN])
    rcases c1 with ⟨x1, j1⟩ | ⟨p, j1, i⟩ | ⟨T, j1, i⟩ | i
    · exact absurd hc1t (by simp [hubG])
    rotate_left
    · exact absurd hc1t (by simp [hubG])
    · exact absurd hc1t (by simp [hubG])
    have h1 : p.1.1 = x ∧ j1 = j := by simpa [hubG] using hc1t
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨c2, hc2, hc2t⟩ := hL.succ _ hc1 (by simp [hubG, tN])
    rcases c2 with ⟨x2, j2⟩ | ⟨p2, j2, i2⟩ | ⟨T, j2, i2⟩ | i2
    · exact absurd hc2t (by simp [hubG])
    · exact absurd hc2t (by simp [hubG])
    rotate_left
    · exact absurd hc2t (by simp [hubG])
    have h2 : T = p.1.2 ∧ j2 = j1 ∧ i2 = i := by simpa [hubG] using hc2t
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨c3, hc3, hc3t⟩ := hL.succ _ hc2 (by simp [hubG, tN])
    rcases c3 with ⟨x3, j3⟩ | ⟨p3, j3, i3⟩ | ⟨T3, j3, i3⟩ | i3
    · exact absurd hc3t (by simp [hubG])
    · exact absurd hc3t (by simp [hubG])
    · exact absurd hc3t (by simp [hubG])
    have h3 : i3 = i2 := by simpa [hubG] using hc3t
    subst h3
    refine ⟨(p, j2, i3), ?_⟩
    symm
    apply loc_sub_eq (hubG N I) (loc_of_isPath (hubG N I) sN_ne_tN (pa_isPath _)) hL
    intro a h'
    simp only [pa, Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl | rfl | rfl
    · exact ha
    · exact hc1
    · exact hc2
    · exact hc3
  · rintro ⟨y, rfl⟩
    exact pa_isPath y

lemma pa_inj {y y' : PL N I} (h : pa N I y = pa N I y') : y = y' := by
  have : aB N I y.1 y.2.1 y.2.2 ∈ pa N I y' := h ▸ (mem_pa _ y).2 (Or.inr (Or.inl rfl))
  rw [mem_pa] at this
  obtain ⟨p, j, i⟩ := y
  obtain ⟨p', j', i'⟩ := y'
  rcases this with h1 | h1 | h1 | h1
  · simp [aA, aB] at h1
  · simp only [aB, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1; rfl
  · simp [aC, aB] at h1
  · simp [aH, aB] at h1

/-- `S` separates the paths -/
def Sep (S : Finset (Arc N I)) : Prop := ∀ y y' : PL N I, S ∩ pa N I y = S ∩ pa N I y' → y = y'

lemma ident_iff_sep (S : Finset (Arc N I)) : Ident (hubG N I) (sN N I) (tN N I) S ↔ Sep S := by
  constructor
  · intro h y y' hyy
    by_contra hne
    obtain ⟨e, heS, hx⟩ := h _ _ (pa_isPath y) (pa_isPath y') (fun h' => hne (pa_inj h'))
    apply hx
    have := congrArg (e ∈ ·) hyy
    simpa [heS] using this
  · intro h P Q hP hQ hne
    obtain ⟨y, rfl⟩ := (isPath_iff P).1 hP
    obtain ⟨y', rfl⟩ := (isPath_iff Q).1 hQ
    have hyy : S ∩ pa N I y ≠ S ∩ pa N I y' := fun h' => hne (by rw [h y y' h'])
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ S ∩ pa N I y ↔ a ∈ S ∩ pa N I y') := by
      by_contra hc
      push Not at hc
      exact hyy (Finset.ext hc)
    simp only [Finset.mem_inter] at ha
    refine ⟨a, ?_, ?_⟩
    · by_contra haS; simp [haS] at ha
    · by_cases h1 : a ∈ pa N I y <;> by_cases h2 : a ∈ pa N I y' <;> simp_all

/-! ### Frequency two -/

lemma two_of_graph {x : Fin I.n}
    (h : (Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T)).card = 2) :
    ∃ T1 T2, T1 ≠ T2 ∧ x ∈ I.sets.get T1 ∧ x ∈ I.sets.get T2 := by
  obtain ⟨T1, T2, hne, hs⟩ := Finset.card_eq_two.1 h
  have h1 : T1 ∈ Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T) := by
    rw [hs]; simp
  have h2 : T2 ∈ Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T) := by
    rw [hs]; simp
  exact ⟨T1, T2, hne, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩

lemma third_of_graph {x : Fin I.n}
    (h : (Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T)).card = 2)
    {T1 T2 T3 : Fin I.sets.length} (hne : T1 ≠ T2) (h1 : x ∈ I.sets.get T1)
    (h2 : x ∈ I.sets.get T2) (h3 : x ∈ I.sets.get T3) : T3 = T1 ∨ T3 = T2 := by
  have hsub : ({T1, T2} : Finset _) ⊆ Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T) := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair hne])
  have : T3 ∈ Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩
  rw [← heq] at this
  simpa using this

/-! ### Lower bound -/

/-- the subsets marked in block `j`, copy `i` -/
def U (S : Finset (Arc N I)) (j : Fin N) (i : Fin (numL N I)) : Finset (Fin I.sets.length) :=
  Finset.univ.filter fun T => aC N I T j i ∈ S ∨
    ∃ x : Fin I.n, ∃ h : x ∈ I.sets.get T, aB N I ⟨(x, T), h⟩ j i ∈ S

lemma U_cover {S : Finset (Arc N I)} (hS : Sep S)
    (hG : ∀ x : Fin I.n, ∃ T1 T2, T1 ≠ T2 ∧ x ∈ I.sets.get T1 ∧ x ∈ I.sets.get T2)
    (j : Fin N) (i : Fin (numL N I)) : I.IsCover (U S j i) := by
  intro x
  obtain ⟨T1, T2, hne, h1, h2⟩ := hG x
  by_contra hc
  push Not at hc
  have n1 : T1 ∉ U S j i := fun h => hc T1 h h1
  have n2 : T2 ∉ U S j i := fun h => hc T2 h h2
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists] at n1 n2
  have := hS (⟨(x, T1), h1⟩, j, i) (⟨(x, T2), h2⟩, j, i) (by
    ext a
    simp only [Finset.mem_inter, mem_pa]
    constructor
    · rintro ⟨ha, h | h | h | h⟩
      · exact ⟨ha, Or.inl h⟩
      · exact absurd (h ▸ ha) (n1.2 x h1)
      · exact absurd (h ▸ ha) n1.1
      · exact ⟨ha, Or.inr (Or.inr (Or.inr h))⟩
    · rintro ⟨ha, h | h | h | h⟩
      · exact ⟨ha, Or.inl h⟩
      · exact absurd (h ▸ ha) (n2.2 x h2)
      · exact absurd (h ▸ ha) n2.1
      · exact ⟨ha, Or.inr (Or.inr (Or.inr h))⟩)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  exact hne this.1.2

/-- the label `(T, j, i)` of an arc `(u_{x,j}, v_{T,j,i})` or `(v_{T,j,i}, w_i)` -/
def lab : Arc N I → Option ((_ : Fin N × Fin (numL N I)) × Fin I.sets.length)
  | Sum.inr (Sum.inl (p, j, i)) => some ⟨(j, i), p.1.2⟩
  | Sum.inr (Sum.inr (Sum.inl (T, j, i))) => some ⟨(j, i), T⟩
  | _ => none

lemma sum_U_le (S : Finset (Arc N I)) :
    ∑ ji : Fin N × Fin (numL N I), (U S ji.1 ji.2).card ≤ S.card := by
  classical
  have h1 : ∑ ji : Fin N × Fin (numL N I), (U S ji.1 ji.2).card =
      ((Finset.univ.sigma fun ji : Fin N × Fin (numL N I) => U S ji.1 ji.2).map
        ⟨some, Option.some_injective _⟩).card := by
    rw [Finset.card_map, Finset.card_sigma]
  rw [h1]
  apply Finset.card_le_card_of_surjOn lab
  rintro _ hτ
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk] at hτ
  obtain ⟨⟨⟨j, i⟩, T⟩, hT, rfl⟩ := hτ
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  rcases hT with hC | ⟨x, hx, hB⟩
  · exact ⟨_, hC, rfl⟩
  · exact ⟨_, hB, rfl⟩

theorem lower {S : Finset (Arc N I)} (hS : Sep S)
    (hG : ∀ x : Fin I.n, ∃ T1 T2, T1 ≠ T2 ∧ x ∈ I.sets.get T1 ∧ x ∈ I.sets.get T2)
    (hN : 0 < N) (hL : 0 < numL N I) :
    ∃ C : Finset (Fin I.sets.length), I.IsCover C ∧ N * numL N I * C.card ≤ S.card := by
  have hne : (Finset.univ : Finset (Fin N × Fin (numL N I))).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hL⟩), Finset.mem_univ _⟩
  obtain ⟨ji, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun ji => (U S ji.1 ji.2).card) hne
  refine ⟨U S ji.1 ji.2, U_cover hS hG _ _, ?_⟩
  calc N * numL N I * (U S ji.1 ji.2).card
      = ∑ _k : Fin N × Fin (numL N I), (U S ji.1 ji.2).card := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ ≤ ∑ k : Fin N × Fin (numL N I), (U S k.1 k.2).card :=
        Finset.sum_le_sum fun k _ => hmin k (Finset.mem_univ _)
    _ ≤ S.card := sum_U_le S

/-! ### Upper bound -/

/-- all `(s, u_{x,j})`, all `(w_i, t)` and `(v_{T,j,i}, w_i)` for `T ∈ C` -/
def Sup (C : Finset (Fin I.sets.length)) : Finset (Arc N I) :=
  (Finset.univ.image fun xj : Fin I.n × Fin N => aA N I xj.1 xj.2) ∪
    (Finset.univ.image fun i => aH N I i) ∪
    ((C ×ˢ (Finset.univ : Finset (Fin N × Fin (numL N I)))).image fun τ => aC N I τ.1 τ.2.1 τ.2.2)

lemma card_Sup (C : Finset (Fin I.sets.length)) :
    (Sup (N := N) C).card ≤ I.n * N + numL N I + C.card * (N * numL N I) := by
  unfold Sup
  refine (Finset.card_union_le _ _).trans ?_
  refine add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_
  · refine Finset.card_image_le.trans ?_; simp
  · refine Finset.card_image_le.trans ?_; simp
  · refine Finset.card_image_le.trans ?_; simp [Finset.card_product]

lemma aA_mem_Sup (C : Finset (Fin I.sets.length)) (x : Fin I.n) (j : Fin N) :
    aA N I x j ∈ Sup (N := N) C := by
  simp only [Sup, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨(x, j), rfl⟩)

lemma aH_mem_Sup (C : Finset (Fin I.sets.length)) (i : Fin (numL N I)) :
    aH N I i ∈ Sup (N := N) C := by
  simp only [Sup, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

lemma aC_mem_Sup {C : Finset (Fin I.sets.length)} {T : Fin I.sets.length} (hT : T ∈ C)
    (j : Fin N) (i : Fin (numL N I)) : aC N I T j i ∈ Sup (N := N) C := by
  simp only [Sup, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_product]
  exact Or.inr ⟨(T, j, i), ⟨hT, trivial⟩, rfl⟩

theorem upper {C : Finset (Fin I.sets.length)} (hC : I.IsCover C)
    (hG : ∀ x : Fin I.n,
      (Finset.univ.filter (fun T : Fin I.sets.length => x ∈ I.sets.get T)).card = 2) :
    Sep (Sup (N := N) C) := by
  rintro ⟨⟨⟨x, T⟩, hT⟩, j, i⟩ ⟨⟨⟨x', T'⟩, hT'⟩, j', i'⟩ h
  have mem : ∀ a, a ∈ Sup (N := N) C → a ∈ pa N I (⟨(x, T), hT⟩, j, i) →
      a ∈ pa N I (⟨(x', T'), hT'⟩, j', i') := by
    intro a h1 h2
    have : a ∈ Sup (N := N) C ∩ pa N I (⟨(x, T), hT⟩, j, i) := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [h] at this
    exact (Finset.mem_inter.1 this).2
  have hA := mem _ (aA_mem_Sup C x j) (by simp [mem_pa])
  rw [mem_pa] at hA
  simp only [aA, aB, aC, aH, reduceCtorEq, or_false, Sum.inl.injEq, Prod.mk.injEq] at hA
  obtain ⟨rfl, rfl⟩ := hA
  have hH := mem _ (aH_mem_Sup C i) (by simp [mem_pa])
  rw [mem_pa] at hH
  simp only [aA, aB, aC, aH, reduceCtorEq, false_or, Sum.inr.injEq] at hH
  subst hH
  by_cases hTT : T = T'
  · subst hTT; rfl
  exfalso
  obtain ⟨T'', hT''C, hxT''⟩ := hC x
  rcases third_of_graph (hG x) hTT hT hT' hxT'' with rfl | rfl
  · have hc := mem _ (aC_mem_Sup hT''C j i) (by simp [mem_pa])
    rw [mem_pa] at hc
    simp [aA, aB, aC, aH] at hc
    exact hTT hc
  · have h' : ∀ a, a ∈ Sup (N := N) C → a ∈ pa N I (⟨(x, T''), hT'⟩, j, i) →
        a ∈ pa N I (⟨(x, T), hT⟩, j, i) := by
      intro a h1 h2
      have : a ∈ Sup (N := N) C ∩ pa N I (⟨(x, T''), hT'⟩, j, i) := Finset.mem_inter.2 ⟨h1, h2⟩
      rw [← h] at this
      exact (Finset.mem_inter.1 this).2
    have hc := h' _ (aC_mem_Sup hT''C j i) (by simp [mem_pa])
    rw [mem_pa] at hc
    simp [aA, aB, aC, aH] at hc
    exact hTT hc.symm

end IdentifyControl.Hub

end

-- ===== Solutions/IC44X.lean =====
section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # The explicit hub instance is isomorphic to the typed gadget, and is a DAG -/

namespace IdentifyControl.Hub

open ICT IC411 SetCoverThreshold.SetCover Finset

variable {N : ℕ} {I : SCInstance}

lemma mul_add_inj {a a' b b' B : ℕ} (hb : b < B) (hb' : b' < B) (h : a * B + b = a' * B + b') :
    a = a' ∧ b = b' := by
  have key : a = a' := by
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · have : (a + 1) * B ≤ a' * B := Nat.mul_le_mul_right _ h1
      have : (a + 1) * B = a * B + B := by ring
      omega
    · exact h1
    · have : (a' + 1) * B ≤ a * B := Nat.mul_le_mul_right _ h1
      have : (a' + 1) * B = a' * B + B := by ring
      omega
  subst key
  exact ⟨rfl, by omega⟩

lemma num_val_s : (num N I (Sum.inl false)).val = 0 := rfl

/-- the kind of a node, ordered as the numbering -/
def kN : Node I.n I.sets.length N (numL N I) → ℕ
  | Sum.inl false => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3
  | Sum.inl true => 4

/-- the first number of each kind -/
def lo (N : ℕ) (I : SCInstance) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1 + N * I.n
  | 3 => 1 + N * I.n + numL N I * N * I.sets.length
  | 4 => 1 + N * I.n + numL N I * N * I.sets.length + numL N I
  | _ => 2 + N * I.n + numL N I * N * I.sets.length + numL N I

lemma num_mem (a : Node I.n I.sets.length N (numL N I)) :
    lo N I (kN a) ≤ (num N I a).val ∧ (num N I a).val < lo N I (kN a + 1) := by
  rcases a with (_ | _) | ⟨x, j⟩ | ⟨T, j, i⟩ | i
  · simp [num, kN, lo]
  · simp only [num, kN, lo]; omega
  · have := lt_mul_aux j.isLt x.isLt
    simp only [num, kN, lo]; omega
  · have := lt_mul_aux (lt_mul_aux i.isLt j.isLt) T.isLt
    simp only [num, kN, lo]; omega
  · have := i.isLt
    simp only [num, kN, lo]; omega

lemma kN_le (a : Node I.n I.sets.length N (numL N I)) : kN a ≤ 4 := by
  rcases a with (_ | _) | _ | _ | _ <;> simp [kN]

lemma lo_mono {k k' : ℕ} (h : k < k') (hk' : k' ≤ 4) : lo N I (k + 1) ≤ lo N I k' := by
  interval_cases k' <;> interval_cases k <;> simp only [lo] <;> omega

lemma num_inj : Function.Injective (num N I) := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := num_mem a
  have hb := num_mem b
  have hk : kN a = kN b := by
    rcases lt_trichotomy (kN a) (kN b) with h1 | h1 | h1
    · have := lo_mono (N := N) (I := I) h1 (kN_le b); omega
    · exact h1
    · have := lo_mono (N := N) (I := I) h1 (kN_le a); omega
  rcases a with (_ | _) | ⟨x, j⟩ | ⟨T, j, i⟩ | i <;>
    rcases b with (_ | _) | ⟨x', j'⟩ | ⟨T', j', i'⟩ | i' <;>
    simp only [kN] at hk <;> try omega
  · rfl
  · rfl
  · simp only [num] at hv
    obtain ⟨h1, h2⟩ := mul_add_inj x.isLt x'.isLt (by omega : j.val * I.n + x.val = j'.val * I.n + x'.val)
    rw [Fin.ext h1, Fin.ext h2]
  · simp only [num] at hv
    obtain ⟨h3, h4⟩ := mul_add_inj T.isLt T'.isLt (by omega :
        (i.val * N + j.val) * I.sets.length + T.val = (i'.val * N + j'.val) * I.sets.length + T'.val)
    obtain ⟨h5, h6⟩ := mul_add_inj j.isLt j'.isLt h3
    rw [Fin.ext h4, Fin.ext h5, Fin.ext h6]
  · simp only [num] at hv
    rw [Fin.ext (by omega : i.val = i'.val)]

lemma card_node : Fintype.card (Node I.n I.sets.length N (numL N I)) = numNodes N I := by
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, numNodes]
  ring

/-- the numbering as an equivalence -/
noncomputable def numE : Node I.n I.sets.length N (numL N I) ≃ Fin (numNodes N I) :=
  Equiv.ofBijective (num N I)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨num_inj, by rw [card_node, Fintype.card_fin]⟩)

/-! ### The arc list -/

lemma nodup_flatMap_of {α β : Type} {l : List α} (hl : l.Nodup) (f : α → List β) (g : β → Option α)
    (hf : ∀ a ∈ l, (f a).Nodup) (hg : ∀ a ∈ l, ∀ y ∈ f a, g y = some a) : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  have : l.Pairwise (fun a b => a ∈ l → b ∈ l → (f a).Disjoint (f b)) := by
    refine List.Pairwise.imp ?_ hl
    intro a b hab ha hb
    rw [List.disjoint_left]
    intro y hya hyb
    exact hab (Option.some_injective _ ((hg a ha y hya).symm.trans (hg b hb y hyb)))
  rw [List.pairwise_iff_get] at this ⊢
  intro i j hij
  exact this i j hij (List.get_mem _ _) (List.get_mem _ _)

lemma nodup_append_of {β : Type} {l₁ l₂ : List β} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ y ∈ l₁, ∀ z ∈ l₂, y ≠ z) : (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  exact ⟨h₁, h₂, fun y hy z hz => h y hy z hz⟩

/-- the kind of an arc -/
def kind : Arc N I → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

def gJ : Arc N I → Option (Fin N)
  | Sum.inl (_, j) => some j
  | Sum.inr (Sum.inl (_, j, _)) => some j
  | Sum.inr (Sum.inr (Sum.inl (_, j, _))) => some j
  | _ => none

def gI : Arc N I → Option (Fin (numL N I))
  | Sum.inr (Sum.inl (_, _, i)) => some i
  | Sum.inr (Sum.inr (Sum.inl (_, _, i))) => some i
  | Sum.inr (Sum.inr (Sum.inr i)) => some i
  | _ => none

def gX : Arc N I → Option (Fin I.n)
  | Sum.inr (Sum.inl (p, _, _)) => some p.1.1
  | _ => none

def gT : Arc N I → Option (Fin I.sets.length)
  | Sum.inr (Sum.inl (p, _, _)) => some p.1.2
  | _ => none

/-- the four parts of the arc list -/
def partA (N : ℕ) (I : SCInstance) : List (Arc N I) :=
  (List.finRange N).flatMap fun j => (List.finRange I.n).map fun x => Sum.inl (x, j)
def partB (N : ℕ) (I : SCInstance) : List (Arc N I) :=
  (List.finRange (numL N I)).flatMap fun i => (List.finRange N).flatMap fun j =>
    (List.finRange I.n).flatMap fun x => (List.finRange I.sets.length).flatMap fun T =>
      if h : x ∈ I.sets.get T then [Sum.inr (Sum.inl (⟨(x, T), h⟩, j, i))] else []
def partC (N : ℕ) (I : SCInstance) : List (Arc N I) :=
  (List.finRange (numL N I)).flatMap fun i => (List.finRange N).flatMap fun j =>
    (List.finRange I.sets.length).map fun T => Sum.inr (Sum.inr (Sum.inl (T, j, i)))
def partH (N : ℕ) (I : SCInstance) : List (Arc N I) :=
  (List.finRange (numL N I)).map fun i => Sum.inr (Sum.inr (Sum.inr i))

lemma arcList_eq : arcList N I = partA N I ++ partB N I ++ partC N I ++ partH N I := rfl

lemma kind_A : ∀ y ∈ partA N I, kind y = 0 := by
  intro y hy
  simp only [partA, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hy
  obtain ⟨j, x, rfl⟩ := hy; rfl

lemma kind_B : ∀ y ∈ partB N I, kind y = 1 := by
  intro y hy
  simp only [partB, List.mem_flatMap, List.mem_finRange, true_and] at hy
  obtain ⟨i, j, x, T, hy⟩ := hy
  split_ifs at hy with h
  · simp only [List.mem_singleton] at hy; subst hy; rfl
  · simp at hy

lemma kind_C : ∀ y ∈ partC N I, kind y = 2 := by
  intro y hy
  simp only [partC, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hy
  obtain ⟨i, j, T, rfl⟩ := hy; rfl

lemma kind_H : ∀ y ∈ partH N I, kind y = 3 := by
  intro y hy
  simp only [partH, List.mem_map, List.mem_finRange, true_and] at hy
  obtain ⟨i, rfl⟩ := hy; rfl

lemma nodup_A : (partA N I).Nodup := by
  refine nodup_flatMap_of (List.nodup_finRange _) _ gJ (fun j _ => ?_) ?_
  · exact (List.nodup_finRange _).map (fun x y h => by simpa using h)
  · intro j _ y hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hy
    obtain ⟨x, rfl⟩ := hy; rfl

lemma nodup_B : (partB N I).Nodup := by
  refine nodup_flatMap_of (List.nodup_finRange _) _ gI (fun i _ => ?_) ?_
  · refine nodup_flatMap_of (List.nodup_finRange _) _ gJ (fun j _ => ?_) ?_
    · refine nodup_flatMap_of (List.nodup_finRange _) _ gX (fun x _ => ?_) ?_
      · refine nodup_flatMap_of (List.nodup_finRange _) _ gT (fun T _ => ?_) ?_
        · split_ifs <;> simp
        · intro T _ y hy
          split_ifs at hy with h
          · simp only [List.mem_singleton] at hy; subst hy; rfl
          · simp at hy
      · intro x _ y hy
        simp only [List.mem_flatMap, List.mem_finRange, true_and] at hy
        obtain ⟨T, hy⟩ := hy
        split_ifs at hy with h
        · simp only [List.mem_singleton] at hy; subst hy; rfl
        · simp at hy
    · intro j _ y hy
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hy
      obtain ⟨x, T, hy⟩ := hy
      split_ifs at hy with h
      · simp only [List.mem_singleton] at hy; subst hy; rfl
      · simp at hy
  · intro i _ y hy
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hy
    obtain ⟨j, x, T, hy⟩ := hy
    split_ifs at hy with h
    · simp only [List.mem_singleton] at hy; subst hy; rfl
    · simp at hy

lemma nodup_C : (partC N I).Nodup := by
  refine nodup_flatMap_of (List.nodup_finRange _) _ gI (fun i _ => ?_) ?_
  · refine nodup_flatMap_of (List.nodup_finRange _) _ gJ (fun j _ => ?_) ?_
    · exact (List.nodup_finRange _).map (fun x y h => by simpa using h)
    · intro j _ y hy
      simp only [List.mem_map, List.mem_finRange, true_and] at hy
      obtain ⟨T, rfl⟩ := hy; rfl
  · intro i _ y hy
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hy
    obtain ⟨j, T, rfl⟩ := hy; rfl

lemma nodup_H : (partH N I).Nodup :=
  (List.nodup_finRange _).map (fun x y h => by simpa using h)

lemma nodup_arcList : (arcList N I).Nodup := by
  rw [arcList_eq]
  refine nodup_append_of (nodup_append_of (nodup_append_of nodup_A nodup_B ?_) nodup_C ?_) nodup_H ?_
  · intro y hy z hz h; have := kind_A y hy; rw [h, kind_B z hz] at this; omega
  · intro y hy z hz h
    have := kind_C z hz
    rw [← h] at this
    rcases List.mem_append.1 hy with hy | hy
    · rw [kind_A y hy] at this; omega
    · rw [kind_B y hy] at this; omega
  · intro y hy z hz h
    have := kind_H z hz
    rw [← h] at this
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · rw [kind_A y hy] at this; omega
      · rw [kind_B y hy] at this; omega
    · rw [kind_C y hy] at this; omega

lemma mem_arcList (a : Arc N I) : a ∈ arcList N I := by
  rcases a with ⟨x, j⟩ | ⟨⟨⟨x, T⟩, h⟩, j, i⟩ | ⟨T, j, i⟩ | i
  · simp [arcList]
  · simp only [arcList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    left; left; right
    exact ⟨i, j, x, T, by rw [dif_pos (show x ∈ I.sets.get T from h)]; simp⟩
  · simp [arcList]
  · simp [arcList]

/-- the listing of the arcs as an equivalence -/
noncomputable def arcE : Arc N I ≃ Fin (hubInst N I).G.arcs.length :=
  (List.Nodup.getEquivOfForallMemList (arcList N I) nodup_arcList mem_arcList).symm.trans
    (finCongr (by simp [hubInst]))

lemma get_map_of {α β : Type} (l : List α) (f : α → β) (k : Fin (l.map f).length)
    (k' : Fin l.length) (hk : k.val = k'.val) : (l.map f).get k = f (l.get k') := by
  simp [List.get_eq_getElem, hk]

lemma arcE_get (a : Arc N I) :
    (hubInst N I).G.arcs.get (arcE a) = (num N I ((hubG N I).tail a), num N I ((hubG N I).head a)) := by
  set e := List.Nodup.getEquivOfForallMemList (arcList N I) nodup_arcList mem_arcList with he
  have h1 : (arcList N I).get (e.symm a) = a := by
    have := e.apply_symm_apply a
    simpa [he] using this
  refine (get_map_of (arcList N I) (fun a => (num N I ((hubG N I).tail a), num N I ((hubG N I).head a)))
    (arcE a) (e.symm a) rfl).trans ?_
  rw [h1]

lemma ht (a : Arc N I) :
    (hubInst N I).G.toDigraph.tail (arcE a) = numE ((hubG N I).tail a) := by
  simp only [DigraphInst.toDigraph, arcE_get]; rfl

lemma hh (a : Arc N I) :
    (hubInst N I).G.toDigraph.head (arcE a) = numE ((hubG N I).head a) := by
  simp only [DigraphInst.toDigraph, arcE_get]; rfl

lemma num_lt (a : Arc N I) : (num N I ((hubG N I).tail a)).val < (num N I ((hubG N I).head a)).val := by
  rcases a with ⟨x, j⟩ | ⟨⟨⟨x, T⟩, h⟩, j, i⟩ | ⟨T, j, i⟩ | i
  · simp only [hubG, num]; omega
  · simp only [hubG, num]
    have := lt_mul_aux j.isLt x.isLt
    omega
  · simp only [hubG, num]
    have := lt_mul_aux (lt_mul_aux i.isLt j.isLt) T.isLt
    omega
  · simp only [hubG, num]; omega

theorem hub_dag : (hubInst N I).G.toDigraph.IsDAG := by
  apply isDAG_of_pot _ (fun v => v.val)
  intro e
  obtain ⟨a, rfl⟩ := arcE.surjective e
  rw [ht, hh]
  exact num_lt a

theorem hub_ident (S : Finset (Arc N I)) :
    IsIdentifying ((hubInst N I).G.toDigraph.Xpath (hubInst N I).s (hubInst N I).t)
      (S.map arcE.toEmbedding) ↔ Sep S := by
  rw [ident_iff]
  have := ident_iso (hubG N I) (hubInst N I).G.toDigraph numE arcE ht hh (sN N I) (tN N I) S
  rw [← ident_iff_sep]
  exact this

end IdentifyControl.Hub

end

-- ===== Solutions/IC44R.lean =====
section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

/-! # From path-identifying sets to Vertex Cover: the corrected reduction of Theorem 4.4 -/

namespace IdentifyControl.Hub

open SetCoverThreshold.SetCover

lemma h_count_ofFn {m : ℕ} (S : Finset (Fin m)) :
    (List.ofFn fun i : Fin m => decide (i ∈ S)).count true = S.card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  have : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_rhs => rw [this]
  rw [Fin.univ_def]
  simp [Finset.filter, List.countP_eq_length_filter, Function.comp_def]

lemma h_id : CookPvsNP.PolyTimeComputable (fun x : List (Option Bool) => x) := by
  have h : (fun x : List (Option Bool) => x) = SCT.mealy (fun (_ : Unit) (a : Option Bool) => ((), [a])) () := by
    funext x
    induction x with
    | nil => rfl
    | cons a x ih => simp only [SCT.mealy]; rw [← ih]; rfl
  rw [h]
  exact SCT.mealy_polyTime _ _

/-- the numerical core: `v ≤ (2 - ε) (c + 2 / N) ≤ (2 - ε / 2) c` -/
lemma estimateH {ε : ℝ} (hε : 0 < ε) (h2 : 0 ≤ 2 - ε) {N n c s : ℕ} (hN : 8 / ε ≤ N) (hNpos : 0 < N)
    (hn : 0 < n) (hc : 1 ≤ c)
    (hs : (s : ℝ) ≤ (2 - ε) * ((n * N + N * n + c * (N * (N * n)) : ℕ) : ℝ)) :
    ((s / (N * (N * n)) : ℕ) : ℝ) ≤ (2 - ε / 2) * c := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hD : (0 : ℝ) < (N : ℝ) * (N * n) := by positivity
  have hdiv : ((s / (N * (N * n)) : ℕ) : ℝ) ≤ (s : ℝ) / ((N : ℝ) * (N * n)) := by
    have := Nat.cast_div_le (α := ℝ) (m := s) (n := N * (N * n))
    simpa using this
  refine hdiv.trans ?_
  rw [div_le_iff₀ hD]
  push_cast at hs
  have hN8 : 8 ≤ (N : ℝ) * ε := by
    have := (div_le_iff₀ hε).1 hN
    linarith
  -- (2 - ε) (2 N n + c N² n) ≤ (2 - ε/2) c N² n  ⟸  2 (2 - ε) ≤ (ε/2) c N
  have key : (2 - ε) * 2 ≤ ε / 2 * c * N := by
    have : ε / 2 * c * N ≥ ε / 2 * 1 * N := by
      apply mul_le_mul_of_nonneg_right _ hNR.le
      exact mul_le_mul_of_nonneg_left hcR (by linarith)
    nlinarith
  have hNn : (0 : ℝ) ≤ (N : ℝ) * n := by positivity
  calc (s : ℝ) ≤ (2 - ε) * (n * N + N * n + c * (N * (N * n))) := hs
    _ = ((2 - ε) * 2 + (2 - ε) * c * N) * (N * n) := by ring
    _ ≤ (ε / 2 * c * N + (2 - ε) * c * N) * (N * n) := by
        apply mul_le_mul_of_nonneg_right _ hNn; linarith
    _ = (2 - ε / 2) * c * (N * (N * n)) := by ring

theorem identH_main (ε : ℝ) (hε : 0 < ε) (A : List Sym → List Sym)
    (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : STInst, I.G.toDigraph.IsDAG →
      ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
        IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
        ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
          (S.card : ℝ) ≤ (2 - ε) * S'.card) :
    VC.ApproximableWithin (2 - ε / 2) := by
  obtain ⟨N, hNpos, hN8⟩ : ∃ N : ℕ, 0 < N ∧ 8 / ε ≤ N := by
    refine ⟨⌈8 / ε⌉₊ + 1, Nat.succ_pos _, ?_⟩
    have := Nat.le_ceil (8 / ε)
    push_cast; linarith
  obtain ⟨G, hG, hGe⟩ := encoderH N
  obtain ⟨D, hD, hDe⟩ := decoderH N hNpos
  have hAG : CookPvsNP.PolyTimeComputable (A ∘ G) := CookPvsNP.polyTimeComputable_comp G A hG hA
  have hT := CookPvsNP.polyTimeComputable_tagged_pair _ _ h_id hAG
  refine ⟨_, CookPvsNP.polyTimeComputable_comp _ D hT hD, 1, ?_⟩
  intro I hn hGr
  have hG2 : ∀ x : Fin I.n, ∃ T1 T2, T1 ≠ T2 ∧ x ∈ I.sets.get T1 ∧ x ∈ I.sets.get T2 :=
    fun x => two_of_graph (hGr x)
  have hL : 0 < numL N I := Nat.mul_pos hNpos hn
  obtain ⟨S, hAS, hSid, hSr⟩ := hspec (hubInst N I) hub_dag
  have hout : ((D ∘ fun x => x.map (some ∘ Sum.inl) ++ none :: ((A ∘ G) x).map (some ∘ Sum.inr))
      I.encode).length = S.card / (N * numL N I) := by
    simp only [Function.comp_apply, hGe, hAS, encSet]
    rw [hDe _ _ hn, List.length_replicate, h_count_ofFn]
  rw [hout]
  -- transport `S` to the typed gadget
  set S₀ : Finset (Arc N I) := S.map arcE.symm.toEmbedding with hS₀
  have hS₀e : S₀.map arcE.toEmbedding = S := by
    rw [hS₀, Finset.map_map]
    convert Finset.map_refl
    ext x; simp
  have hS₀sep : Sep S₀ := by rw [← hub_ident, hS₀e]; exact hSid
  have hS₀card : S₀.card = S.card := by rw [hS₀, Finset.card_map]
  constructor
  · obtain ⟨C, hC, hCle⟩ := lower hS₀sep hG2 hNpos hL
    refine ⟨C, hC, ?_⟩
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hNpos hL)]
    rw [hS₀card] at hCle
    calc C.card * (N * numL N I) = N * numL N I * C.card := by ring
      _ ≤ S.card := hCle
  · intro C₀ hC₀
    have hsep := upper (N := N) hC₀ hGr
    have hid : IsIdentifying ((hubInst N I).G.toDigraph.Xpath (hubInst N I).s (hubInst N I).t)
        ((Sup (N := N) C₀).map arcE.toEmbedding) := (hub_ident _).2 hsep
    have hr := hSr _ hid
    rw [Finset.card_map] at hr
    have hcard := card_Sup (N := N) C₀
    have hC₀pos : 1 ≤ C₀.card := by
      obtain ⟨T, hT, _⟩ := hC₀ ⟨0, hn⟩
      exact Finset.card_pos.mpr ⟨T, hT⟩
    have hSupPos : 1 ≤ (Sup (N := N) C₀).card := by
      have : aH N I ⟨0, hL⟩ ∈ Sup (N := N) C₀ := aH_mem_Sup C₀ _
      exact Finset.card_pos.mpr ⟨_, this⟩
    have h2 : 0 ≤ 2 - ε := by
      by_contra hneg
      push Not at hneg
      have : (2 - ε) * ((Sup (N := N) C₀).card : ℝ) < 0 := by
        apply mul_neg_of_neg_of_pos hneg
        exact_mod_cast hSupPos
      have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      linarith
    have hs : (S.card : ℝ) ≤ (2 - ε) *
        ((I.n * N + N * I.n + C₀.card * (N * (N * I.n)) : ℕ) : ℝ) := by
      refine hr.trans (mul_le_mul_of_nonneg_left ?_ h2)
      have : (Sup (N := N) C₀).card ≤ I.n * N + N * I.n + C₀.card * (N * (N * I.n)) := by
        exact hcard
      exact_mod_cast this
    have hfin := estimateH hε h2 hN8 hNpos hn hC₀pos hs
    have e : N * numL N I = N * (N * I.n) := rfl
    rw [e]
    exact hfin

end IdentifyControl.Hub

end


open IdentifyControl in
theorem solution (ε : ℝ) (hε : 0 < ε) (A : List Sym → List Sym)
    (hA : CookPvsNP.PolyTimeComputable A)
    (hspec : ∀ I : STInst, I.G.toDigraph.IsDAG →
      ∃ S : Finset (Fin I.G.arcs.length), A I.enc = encSet S ∧
        IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S ∧
        ∀ S' : Finset (Fin I.G.arcs.length), IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S' →
          (S.card : ℝ) ≤ (2 - ε) * S'.card) :
    VC.ApproximableWithin (2 - ε / 2) :=
  IdentifyControl.Hub.identH_main ε hε A hA hspec
