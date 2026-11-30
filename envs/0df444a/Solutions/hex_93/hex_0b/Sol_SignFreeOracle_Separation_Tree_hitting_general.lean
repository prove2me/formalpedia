-- Prove2me | solution 1 for SignFreeOracle.Separation.Tree.hitting_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:21:26.555996+00:00
-- url     : https://prove2.me/submissions/052e3d46-b1e0-4229-b50a-574687154891

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation

theorem placeChildren_fst_mem (o : ℕ) (ts : List TreeShape) (e : ℕ × ℕ) :
    e ∈ (placeChildren o ts).1 ↔ ∃ i, ∃ h : i < ts.length,
      e = (0, o + ((ts.take i).map TreeShape.size).sum) ∨
      ∃ x ∈ (ts[i]).edges, e = (o + ((ts.take i).map TreeShape.size).sum + x.1,
        o + ((ts.take i).map TreeShape.size).sum + x.2) := by
  induction ts generalizing o with
  | nil => simp [placeChildren]
  | cons t ts ih =>
    simp only [placeChildren, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩ | ⟨i, hi, h | ⟨x, hx, h⟩⟩)
      · exact ⟨0, by simp, Or.inl (by simpa using h)⟩
      · exact ⟨0, by simp, Or.inr ⟨x, by simpa using hx, by simp⟩⟩
      · refine ⟨i + 1, by simpa using hi, Or.inl ?_⟩
        rw [h]; simp [List.take_succ_cons]; omega
      · refine ⟨i + 1, by simpa using hi, Or.inr ⟨x, by simpa using hx, ?_⟩⟩
        rw [h]; simp [List.take_succ_cons]; try (constructor <;> omega)
        try omega
    · rintro ⟨i, hi, h | ⟨x, hx, h⟩⟩
      · cases i with
        | zero => left; simpa using h
        | succ i =>
          right; right
          refine ⟨i, by simpa using hi, Or.inl ?_⟩
          rw [h]; simp [List.take_succ_cons]; omega
      · cases i with
        | zero => right; left; exact ⟨x, by simpa using hx, by simp at h; exact h.symm⟩
        | succ i =>
          right; right
          refine ⟨i, by simpa using hi, Or.inr ⟨x, by simpa using hx, ?_⟩⟩
          rw [h]; simp [List.take_succ_cons]; try (constructor <;> omega)
          try omega

theorem placeChildren_snd_mem (o : ℕ) (ts : List TreeShape) (m : ℕ) :
    m ∈ (placeChildren o ts).2 ↔ ∃ i, ∃ h : i < ts.length,
      ∃ x ∈ (ts[i]).marked, m = o + ((ts.take i).map TreeShape.size).sum + x := by
  induction ts generalizing o with
  | nil => simp [placeChildren]
  | cons t ts ih =>
    simp only [placeChildren, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨i, hi, x, hx, h⟩)
      · exact ⟨0, by simp, x, by simpa using hx, by simp⟩
      · refine ⟨i + 1, by simpa using hi, x, by simpa using hx, ?_⟩
        rw [h]; simp [List.take_succ_cons]; omega
    · rintro ⟨i, hi, x, hx, h⟩
      cases i with
      | zero => left; exact ⟨x, by simpa using hx, by simpa using h.symm⟩
      | succ i =>
        right
        refine ⟨i, by simpa using hi, x, by simpa using hx, ?_⟩
        rw [h]; simp [List.take_succ_cons]; omega

inductive RT where
  | node : Bool → List RT → RT

namespace RT
instance : Inhabited RT := ⟨node false []⟩
def mark : RT → Bool | node b _ => b
def kids : RT → List RT | node _ cs => cs

def shape : RT → TreeShape
  | node b cs => treeNode b (cs.map shape)

def sub : RT → List ℕ → Option RT
  | t, [] => some t
  | node _ cs, i :: p => match cs[i]? with
    | some c => c.sub p
    | none => none

def idx : RT → List ℕ → ℕ
  | _, [] => 0
  | node _ cs, i :: p => 1 + ((cs.take i).map (fun c => c.shape.size)).sum + (cs.getD i default).idx p

theorem shape_node (b : Bool) (cs : List RT) : (node b cs).shape = treeNode b (cs.map shape) := by
  rw [shape]

theorem size_node (b : Bool) (cs : List RT) :
    (node b cs).shape.size = 1 + (cs.map (fun c => c.shape.size)).sum := by
  rw [shape_node]; simp [treeNode, List.map_map, Function.comp_def]

theorem ind {P : RT → Prop} (h : ∀ b cs, (∀ c ∈ cs, P c) → P (node b cs)) : ∀ t, P t
  | node b cs => h b cs (fun c _ => ind h c)
termination_by t => t
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem ‹c ∈ cs›
  omega

def offs (cs : List RT) (i : ℕ) : ℕ := ((cs.take i).map (fun c => c.shape.size)).sum

theorem idx_nil (t : RT) : t.idx [] = 0 := by cases t; rfl

theorem idx_cons (b : Bool) (cs : List RT) (i : ℕ) (p : List ℕ) :
    (node b cs).idx (i :: p) = 1 + offs cs i + (cs.getD i default).idx p := rfl

theorem sub_nil (t : RT) : t.sub [] = some t := by cases t; rfl

theorem sub_cons (b : Bool) (cs : List RT) (i : ℕ) (p : List ℕ) :
    (node b cs).sub (i :: p) = (match cs[i]? with | some c => c.sub p | none => none) := rfl

theorem sub_cons_of_lt (b : Bool) (cs : List RT) (i : ℕ) (p : List ℕ) (h : i < cs.length) :
    (node b cs).sub (i :: p) = cs[i].sub p := by
  rw [sub_cons, List.getElem?_eq_getElem h]

theorem sub_cons_of_ge (b : Bool) (cs : List RT) (i : ℕ) (p : List ℕ) (h : cs.length ≤ i) :
    (node b cs).sub (i :: p) = none := by
  rw [sub_cons, List.getElem?_eq_none h]

def Valid (t : RT) (p : List ℕ) : Prop := (t.sub p).isSome

theorem valid_nil (t : RT) : t.Valid [] := by simp [Valid, sub_nil]

theorem valid_cons {b : Bool} {cs : List RT} {i : ℕ} {p : List ℕ} :
    (node b cs).Valid (i :: p) ↔ ∃ h : i < cs.length, cs[i].Valid p := by
  by_cases h : i < cs.length
  · simp [Valid, sub_cons_of_lt _ _ _ _ h, h]
  · simp [Valid, sub_cons_of_ge b cs i p (by omega), h]

theorem sub_append (t : RT) (p q : List ℕ) : t.sub (p ++ q) = (t.sub p).bind (fun s => s.sub q) := by
  induction p generalizing t with
  | nil => simp [sub_nil]
  | cons i p ih =>
    obtain ⟨b, cs⟩ := t
    by_cases h : i < cs.length
    · simp only [List.cons_append, sub_cons_of_lt _ _ _ _ h, ih]
    · simp [sub_cons_of_ge _ _ _ _ (by omega : cs.length ≤ i)]

theorem valid_of_append {t : RT} {p q : List ℕ} (h : t.Valid (p ++ q)) : t.Valid p := by
  unfold Valid at *
  rw [sub_append] at h
  cases hp : t.sub p with
  | none => simp [hp] at h
  | some s => simp

theorem size_pos (t : RT) : 0 < t.shape.size := by
  cases t; rw [size_node]; omega

theorem offs_succ (cs : List RT) (i : ℕ) (h : i < cs.length) :
    offs cs (i + 1) = offs cs i + cs[i].shape.size := by
  unfold offs
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp

theorem offs_mono (cs : List RT) {i j : ℕ} (h : i ≤ j) : offs cs i ≤ offs cs j := by
  unfold offs
  apply List.Sublist.sum_le_sum
  · exact (List.take_sublist_take_left h).map _
  · simp

theorem offs_le_total (cs : List RT) (i : ℕ) :
    offs cs i ≤ (cs.map (fun c => c.shape.size)).sum := by
  unfold offs
  apply List.Sublist.sum_le_sum
  · exact (List.take_sublist _ _).map _
  · simp

theorem offs_add_lt (cs : List RT) {i j : ℕ} (h : i < j) (hi : i < cs.length) :
    offs cs i + cs[i].shape.size ≤ offs cs j := by
  rw [← offs_succ cs i hi]; exact offs_mono cs h

theorem idx_lt {t : RT} {p : List ℕ} (h : t.Valid p) : t.idx p < t.shape.size := by
  induction p generalizing t with
  | nil => rw [idx_nil]; exact size_pos t
  | cons i p ih =>
    obtain ⟨b, cs⟩ := t
    obtain ⟨hi, hv⟩ := valid_cons.1 h
    have h1 := ih hv
    have h2 := offs_add_lt cs (by omega : i < i + 1) hi
    have h3 := offs_le_total cs (i + 1)
    rw [idx_cons, size_node, List.getD_eq_getElem _ _ hi]
    omega

theorem idx_pos_of_cons {t : RT} {i : ℕ} {p : List ℕ} : 0 < t.idx (i :: p) := by
  obtain ⟨b, cs⟩ := t; rw [idx_cons]; omega

theorem idx_inj {t : RT} {p q : List ℕ} (hp : t.Valid p) (hq : t.Valid q)
    (h : t.idx p = t.idx q) : p = q := by
  induction p generalizing t q with
  | nil =>
    cases q with
    | nil => rfl
    | cons j q => rw [idx_nil] at h; exact absurd h (Nat.ne_of_lt idx_pos_of_cons)
  | cons i p ih =>
    cases q with
    | nil => rw [idx_nil] at h; exact absurd h (Nat.ne_of_gt idx_pos_of_cons)
    | cons j q =>
      obtain ⟨b, cs⟩ := t
      obtain ⟨hi, hv⟩ := valid_cons.1 hp
      obtain ⟨hj, hw⟩ := valid_cons.1 hq
      rw [idx_cons, idx_cons, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
      have l1 := idx_lt hv
      have l2 := idx_lt hw
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := offs_add_lt cs hij hi; omega
      · have : cs[i].idx p = cs[i].idx q := by omega
        rw [ih hv hw this]
      · have := offs_add_lt cs hij hj; omega

theorem exists_block (l : List ℕ) (x : ℕ) (hx : x < l.sum) :
    ∃ i, ∃ h : i < l.length, (l.take i).sum ≤ x ∧ x < (l.take i).sum + l[i] := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hxa : x < a
    · exact ⟨0, by simp, by simp, by simpa using hxa⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih (x - a) (by simp at hx; omega)
      refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
      · simp [List.take_succ_cons]; omega
      · simp [List.take_succ_cons]; omega

theorem idx_surj {t : RT} {v : ℕ} (hv : v < t.shape.size) : ∃ p, t.Valid p ∧ t.idx p = v := by
  induction v using Nat.strong_induction_on generalizing t with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exact ⟨[], valid_nil t, idx_nil t⟩
    · obtain ⟨b, cs⟩ := t
      rw [size_node] at hv
      obtain ⟨i, hi, h1, h2⟩ := exists_block (cs.map (fun c => c.shape.size)) (v - 1) (by omega)
      simp only [List.length_map] at hi
      simp only [List.getElem_map, ← List.map_take] at h1 h2
      have hoff : offs cs i = ((cs.take i).map (fun c => c.shape.size)).sum := rfl
      obtain ⟨p, hp, hpi⟩ := ih (v - 1 - offs cs i) (by omega) (t := cs[i]) (by omega)
      refine ⟨i :: p, valid_cons.2 ⟨hi, hp⟩, ?_⟩
      rw [idx_cons, List.getD_eq_getElem _ _ hi, hpi]; omega

theorem edges_iff (t : RT) (e : ℕ × ℕ) :
    e ∈ t.shape.edges ↔ ∃ p i, t.Valid (p ++ [i]) ∧ e = (t.idx p, t.idx (p ++ [i])) := by
  induction t using RT.ind generalizing e with
  | h b cs ih =>
    rw [shape_node]
    simp only [treeNode]
    rw [placeChildren_fst_mem]
    simp only [List.length_map, List.getElem_map, ← List.map_take, List.map_map, Function.comp_def]
    have hoff : ∀ i, ((cs.take i).map (fun c => c.shape.size)).sum = offs cs i := fun _ => rfl
    simp only [hoff]
    constructor
    · rintro ⟨i, hi, h | ⟨x, hx, h⟩⟩
      · refine ⟨[], i, ?_, ?_⟩
        · exact valid_cons.2 ⟨hi, valid_nil _⟩
        · rw [h, idx_nil]; simp [idx_cons, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi, idx_nil]; try omega
      · obtain ⟨p, j, hv, rfl⟩ := (ih cs[i] (List.getElem_mem hi) x).1 hx
        refine ⟨i :: p, j, valid_cons.2 ⟨hi, hv⟩, ?_⟩
        rw [h]; refine Prod.ext ?_ ?_ <;> simp [idx_cons, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi] <;> omega
    · rintro ⟨p, j, hv, rfl⟩
      cases p with
      | nil =>
        obtain ⟨hj, -⟩ := valid_cons.1 hv
        refine ⟨j, hj, Or.inl ?_⟩
        simp [idx_cons, List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj, idx_nil]; try omega
      | cons i p =>
        obtain ⟨hi, hv'⟩ := valid_cons.1 (by simpa using hv)
        refine ⟨i, hi, Or.inr ⟨(cs[i].idx p, cs[i].idx (p ++ [j])),
          (ih cs[i] (List.getElem_mem hi) _).2 ⟨p, j, hv', rfl⟩, ?_⟩⟩
        simp [idx_cons, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]; try (constructor <;> omega)

theorem marked_iff (t : RT) (x : ℕ) :
    x ∈ t.shape.marked ↔ ∃ p s, t.sub p = some s ∧ s.mark = true ∧ x = t.idx p := by
  induction t using RT.ind generalizing x with
  | h b cs ih =>
    rw [shape_node]
    simp only [treeNode, List.mem_append]
    rw [placeChildren_snd_mem]
    simp only [List.length_map, List.getElem_map, ← List.map_take, List.map_map, Function.comp_def]
    have hoff : ∀ i, ((cs.take i).map (fun c => c.shape.size)).sum = offs cs i := fun _ => rfl
    simp only [hoff]
    constructor
    · rintro (h | ⟨i, hi, y, hy, rfl⟩)
      · refine ⟨[], node b cs, sub_nil _, ?_, ?_⟩
        · cases b <;> simp_all [mark]
        · cases b <;> simp_all [idx_nil]
      · obtain ⟨p, s, hs, hm, rfl⟩ := (ih cs[i] (List.getElem_mem hi) y).1 hy
        refine ⟨i :: p, s, by rw [sub_cons_of_lt _ _ _ _ hi]; exact hs, hm, ?_⟩
        simp [idx_cons, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]; try omega
    · rintro ⟨p, s, hs, hm, rfl⟩
      cases p with
      | nil =>
        left
        rw [sub_nil] at hs; cases hs
        simp [mark] at hm; simp [hm, idx_nil]
      | cons i p =>
        right
        by_cases hi : i < cs.length
        · rw [sub_cons_of_lt _ _ _ _ hi] at hs
          refine ⟨i, hi, cs[i].idx p, (ih cs[i] (List.getElem_mem hi) _).2 ⟨p, s, hs, hm, rfl⟩, ?_⟩
          simp [idx_cons, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]; try omega
        · rw [sub_cons_of_ge _ _ _ _ (by omega)] at hs; cases hs

end RT
end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn

theorem transcript_snd {Q Ans R : Type} (t : ProbeTree Q Ans R) (O : Q → Ans) :
    ∀ e ∈ t.transcript O, e.2 = O e.1 := by
  induction t with
  | done r => simp [ProbeTree.transcript]
  | probe q k ih =>
    intro e he
    simp only [ProbeTree.transcript, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he

theorem transcript_take_congr {Q Ans R : Type} (t : ProbeTree Q Ans R) (O1 O2 : Q → Ans) (k : ℕ)
    (h : ∀ i < k, ∀ e, (t.transcript O1)[i]? = some e → O2 e.1 = O1 e.1) :
    (t.transcript O2).take k = (t.transcript O1).take k := by
  induction t generalizing k with
  | done r => simp [ProbeTree.transcript]
  | probe q c ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : O2 q = O1 q := h 0 (by omega) (q, O1 q) (by simp [ProbeTree.transcript])
      simp only [ProbeTree.transcript, List.take_succ_cons, h0]
      congr 1
      apply ih
      intro i hi e he
      exact h (i + 1) (by omega) e (by simpa [ProbeTree.transcript] using he)

theorem anyGraphQuery_mul {N : ℕ} (G : SimpleGraph (Fin N)) (π φ : Equiv.Perm (Fin N))
    (x : Fin N) (i : ℕ)
    (h : ∀ z, G.Adj (φ.symm (π.symm x)) (φ.symm z) ↔ G.Adj (π.symm x) z) :
    anyGraphQuery G (π * φ) (x, i) = anyGraphQuery G π (x, i) := by
  classical
  have hp : (fun y => G.Adj ((π * φ).symm x) ((π * φ).symm y)) =
      (fun y => G.Adj (π.symm x) (π.symm y)) := by
    funext y
    have e1 : ∀ w, (π * φ).symm w = φ.symm (π.symm w) := by
      intro w; apply (π * φ).injective; simp [Equiv.Perm.mul_apply]
    rw [e1, e1]
    exact propext (h _)
  unfold anyGraphQuery
  simp only [hp]

section Alg
variable {N : ℕ} (G : SimpleGraph (Fin N)) (r0 : Fin N)
  (tr : Fin N → ProbeTree (Fin N × ℕ) (Fin N) Bool)

noncomputable def trans (π : Equiv.Perm (Fin N)) : List ((Fin N × ℕ) × Fin N) :=
  (tr (π r0)).transcript (anyGraphQuery G π)

def LocalAlg : Prop := ∀ π k e, (trans G r0 tr π)[k]? = some e →
  e.1.1 = π r0 ∨ ∃ old ∈ (trans G r0 tr π).take k, e.1.1 = old.2

def AnsAt (π : Equiv.Perm (Fin N)) (j : ℕ) (v : Fin N) : Prop :=
  ∃ e, (trans G r0 tr π)[j]? = some e ∧ π.symm e.2 = v

def AddrAt (π : Equiv.Perm (Fin N)) (j : ℕ) (v : Fin N) : Prop :=
  ∃ e, (trans G r0 tr π)[j]? = some e ∧ π.symm e.1.1 = v

def KnownBy (π : Equiv.Perm (Fin N)) (v : Fin N) (j : ℕ) : Prop :=
  v = r0 ∨ ∃ i < j, AnsAt G r0 tr π i v

def Good (φ : Equiv.Perm (Fin N)) (u : Fin N) : Prop :=
  ∀ z, G.Adj (φ.symm u) (φ.symm z) ↔ G.Adj u z

theorem addr_known (hL : LocalAlg G r0 tr) {π : Equiv.Perm (Fin N)} {j : ℕ} {u : Fin N}
    (h : AddrAt G r0 tr π j u) : KnownBy G r0 tr π u j := by
  obtain ⟨e, he, rfl⟩ := h
  rcases hL π j e he with h1 | ⟨old, hold, h2⟩
  · left; rw [h1]; simp
  · right
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hold
    simp only [List.length_take] at hi
    refine ⟨i, by omega, old, ?_, by rw [h2]⟩
    rw [← hie, List.getElem_take]; simp

theorem trans_mul_take {φ : Equiv.Perm (Fin N)} (hφ : φ r0 = r0) (π : Equiv.Perm (Fin N)) (j : ℕ)
    (h : ∀ i ≤ j, ∀ u, AddrAt G r0 tr π i u → Good G φ u) :
    (trans G r0 tr (π * φ)).take (j + 1) = (trans G r0 tr π).take (j + 1) := by
  unfold trans
  rw [show (π * φ) r0 = π r0 by simp [Equiv.Perm.mul_apply, hφ]]
  apply transcript_take_congr
  intro i hi e he
  obtain ⟨⟨x, idx⟩, a⟩ := e
  apply anyGraphQuery_mul
  intro z
  exact h i (by omega) (π.symm x) ⟨_, he, rfl⟩ z

theorem trans_mul_getElem {φ : Equiv.Perm (Fin N)} (hφ : φ r0 = r0) (π : Equiv.Perm (Fin N)) (j : ℕ)
    (h : ∀ i ≤ j, ∀ u, AddrAt G r0 tr π i u → Good G φ u) {i : ℕ} (hi : i ≤ j) :
    (trans G r0 tr (π * φ))[i]? = (trans G r0 tr π)[i]? := by
  have := congrArg (fun l => l[i]?) (trans_mul_take G r0 tr hφ π j h)
  simpa [List.getElem?_take, show i < j + 1 by omega] using this

end Alg
end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation

namespace RT
def unmark : RT → RT
  | node _ cs => node false (cs.map unmark)

theorem unmark_node (b : Bool) (cs : List RT) : (node b cs).unmark = node false (cs.map unmark) := by
  rw [unmark]

theorem placeChildren_unmark (o : ℕ) (ts : List TreeShape) :
    placeChildren o (ts.map fun t => {t with marked := []}) = ((placeChildren o ts).1, []) := by
  induction ts generalizing o with
  | nil => simp [placeChildren]
  | cons t ts ih => simp [placeChildren, ih]

theorem unmark_shape (t : RT) : t.unmark.shape = {t.shape with marked := []} := by
  induction t using RT.ind with
  | h b cs ih =>
    rw [unmark_node, shape_node, shape_node]
    have : (cs.map unmark).map shape = (cs.map shape).map (fun t => {t with marked := []}) := by
      simp only [List.map_map]
      exact List.map_congr_left (fun c hc => by simp [ih c hc])
    rw [this]
    simp only [treeNode]
    rw [placeChildren_unmark]
    simp [List.map_map, Function.comp_def]

theorem unmark_unmark (t : RT) : t.unmark.unmark = t.unmark := by
  induction t using RT.ind with
  | h b cs ih =>
    rw [unmark_node, unmark_node, List.map_map]
    congr 1
    exact List.map_congr_left (fun c hc => by simp [ih c hc])
end RT

open RT

def pdRT (b : Bool) (br : ℕ) (atts : List RT) : ℕ → RT
  | 0 => node b []
  | h + 1 => node false (List.replicate br (pdRT b br atts h) ++ atts)

theorem pdRT_zero (b : Bool) (br : ℕ) (atts : List RT) : pdRT b br atts 0 = node b [] := rfl
theorem pdRT_succ (b : Bool) (br : ℕ) (atts : List RT) (h : ℕ) :
    pdRT b br atts (h + 1) = node false (List.replicate br (pdRT b br atts h) ++ atts) := rfl

theorem pdRT_shape (br : ℕ) (atts : List RT) (h : ℕ) :
    (pdRT true br atts h).shape = perfectDecorated br (atts.map shape) h := by
  induction h with
  | zero => rw [pdRT_zero, shape_node]; rfl
  | succ h ih =>
    rw [pdRT_succ, shape_node, perfectDecorated, List.map_append, List.map_replicate, ih]

theorem unmark_pdRT (b : Bool) (br : ℕ) (atts : List RT) (h : ℕ) :
    (pdRT b br atts h).unmark = pdRT false br (atts.map unmark) h := by
  induction h with
  | zero => rw [pdRT_zero, unmark_node]; rfl
  | succ h ih => rw [pdRT_succ, unmark_node, List.map_append, List.map_replicate, ih]; rfl

noncomputable def ssList (n : ℕ) : ℕ → List RT
  | 0 => []
  | k + 1 => ssList n k ++ [pdRT true (degree n (k + 1) - 1)
      ((ssList n k).flatMap fun t => List.replicate (Nat.sqrt n) t.unmark) (depth n (k + 1))]

theorem treeList_eq (n k : ℕ) : treeList n k = (ssList n k).map shape := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [treeList, ssList, ih, List.map_append, List.map_singleton, pdRT_shape]
    congr 3
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext t
    rw [List.map_replicate, unmark_shape]

noncomputable def atts (n k : ℕ) : List RT :=
  (ssList n (k - 1)).flatMap fun t => List.replicate (Nat.sqrt n) t.unmark

noncomputable def ssRT (n k : ℕ) : RT := pdRT true (degree n k - 1) (atts n k) (depth n k)

theorem ssList_succ (n k : ℕ) : ssList n (k + 1) = ssList n k ++ [ssRT n (k + 1)] := rfl

theorem ssList_length (n k : ℕ) : (ssList n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ssList_succ]; simp [ih]

theorem selfSimilar_eq (n k : ℕ) (hk : 1 ≤ k) : selfSimilar n k = (ssRT n k).shape := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [selfSimilar, treeList_eq, ssList_succ]
  simp [List.getD_eq_getElem?_getD, ssList_length]

end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section V
variable (t : RT)

noncomputable def vpath (v : Fin t.shape.size) : List ℕ := Classical.choose (idx_surj v.2)

theorem vpath_valid (v : Fin t.shape.size) : t.Valid (vpath t v) :=
  (Classical.choose_spec (idx_surj v.2)).1

theorem idx_vpath (v : Fin t.shape.size) : t.idx (vpath t v) = v.val :=
  (Classical.choose_spec (idx_surj v.2)).2

theorem vpath_inj {u v : Fin t.shape.size} (h : vpath t u = vpath t v) : u = v := by
  apply Fin.ext; rw [← idx_vpath t u, ← idx_vpath t v, h]

theorem vpath_inj_iff {u v : Fin t.shape.size} : vpath t u = vpath t v ↔ u = v :=
  ⟨vpath_inj t, fun h => h ▸ rfl⟩

def vtx (p : List ℕ) (h : t.Valid p) : Fin t.shape.size := ⟨t.idx p, idx_lt h⟩

theorem vpath_vtx (p : List ℕ) (h : t.Valid p) : vpath t (vtx t p h) = p :=
  idx_inj (vpath_valid t _) h (by rw [idx_vpath]; rfl)

theorem vtx_vpath (v : Fin t.shape.size) : vtx t (vpath t v) (vpath_valid t v) = v :=
  vpath_inj t (vpath_vtx t _ _)

def root0 : Fin t.shape.size := ⟨0, size_pos t⟩

theorem vpath_root0 : vpath t (root0 t) = [] :=
  idx_inj (vpath_valid t _) (valid_nil t) (by rw [idx_vpath, idx_nil]; rfl)

theorem eq_root0_iff (v : Fin t.shape.size) : v = root0 t ↔ vpath t v = [] := by
  constructor
  · rintro rfl; exact vpath_root0 t
  · intro h; apply vpath_inj t; rw [h, vpath_root0]

theorem adj_iff (u v : Fin t.shape.size) : (treeGraph t.shape).Adj u v ↔
    (∃ x, vpath t v = vpath t u ++ [x]) ∨ (∃ x, vpath t u = vpath t v ++ [x]) := by
  have key : ∀ a b : Fin t.shape.size, (a.val, b.val) ∈ t.shape.edges ↔
      ∃ x, vpath t b = vpath t a ++ [x] := by
    intro a b
    rw [edges_iff]
    constructor
    · rintro ⟨p, i, hv, he⟩
      simp only [Prod.mk.injEq] at he
      have h1 : vpath t a = p := idx_inj (vpath_valid t a) (valid_of_append hv)
        (by rw [idx_vpath]; exact he.1)
      have h2 : vpath t b = p ++ [i] := idx_inj (vpath_valid t b) hv (by rw [idx_vpath]; exact he.2)
      exact ⟨i, by rw [h2, h1]⟩
    · rintro ⟨x, hx⟩
      refine ⟨vpath t a, x, ?_, ?_⟩
      · rw [← hx]; exact vpath_valid t b
      · rw [← hx, idx_vpath, idx_vpath]
  show u ≠ v ∧ ((u.val, v.val) ∈ t.shape.edges ∨ (v.val, u.val) ∈ t.shape.edges) ↔ _
  rw [key, key]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      exact absurd (congrArg List.length hx) (by simp)

end V

theorem anyGraphQuery_cases {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N))
    (x : Fin N) (i : ℕ) :
    anyGraphQuery G π (x, i) = x ∨ G.Adj (π.symm x) (π.symm (anyGraphQuery G π (x, i))) := by
  classical
  unfold anyGraphQuery
  simp only
  rw [List.getD_eq_getElem?_getD]
  cases h : (((Finset.univ.filter fun y => G.Adj (π.symm x) (π.symm y)).sort (· ≤ ·)))[i]? with
  | none => left; rfl
  | some y =>
    right
    have hm := List.mem_of_getElem? h
    rw [Finset.mem_sort] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    simpa using hm

section Loc
variable (t : RT) (tr : Fin t.shape.size → ProbeTree (Fin t.shape.size × ℕ) (Fin t.shape.size) Bool)

theorem ans_cases {π : Equiv.Perm (Fin t.shape.size)} {j : ℕ} {v : Fin t.shape.size}
    (h : AnsAt (treeGraph t.shape) (root0 t) tr π j v) :
    ∃ u, AddrAt (treeGraph t.shape) (root0 t) tr π j u ∧ (v = u ∨ (treeGraph t.shape).Adj u v) := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨π.symm e.1.1, ⟨e, he, rfl⟩, ?_⟩
  have h2 : e.2 = anyGraphQuery (treeGraph t.shape) π e.1 :=
    transcript_snd _ _ e (List.mem_of_getElem? he)
  rw [h2]
  rcases anyGraphQuery_cases (treeGraph t.shape) π e.1.1 e.1.2 with h3 | h3
  · left; rw [h3]
  · right; exact h3

theorem first_ans_parent (hL : LocalAlg (treeGraph t.shape) (root0 t) tr)
    (π : Equiv.Perm (Fin t.shape.size)) : ∀ j v,
    AnsAt (treeGraph t.shape) (root0 t) tr π j v →
    (∀ i < j, ¬ AnsAt (treeGraph t.shape) (root0 t) tr π i v) → v ≠ root0 t →
    ∃ u x, vpath t v = vpath t u ++ [x] ∧ AddrAt (treeGraph t.shape) (root0 t) tr π j u ∧
      KnownBy (treeGraph t.shape) (root0 t) tr π u j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro v hv hfirst hroot
  obtain ⟨u, hu, hvu⟩ := ans_cases t tr hv
  have hk := addr_known _ _ _ hL hu
  rcases hvu with rfl | hadj
  · rcases hk with h | ⟨i, hi, h⟩
    · exact absurd h hroot
    · exact absurd h (hfirst i hi)
  · rcases (adj_iff t u v).1 hadj with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨u, x, hx, hu, hk⟩
    · exfalso
      have hu0 : u ≠ root0 t := by
        intro h; rw [h, vpath_root0] at hx; simp at hx
      rcases hk with h | ⟨i, hi, hai⟩
      · exact hu0 h
      ·
        classical
        have hex : ∃ i, AnsAt (treeGraph t.shape) (root0 t) tr π i u := ⟨i, hai⟩
        let i0 := Nat.find hex
        have hi0 : AnsAt (treeGraph t.shape) (root0 t) tr π i0 u := Nat.find_spec hex
        have hi0le : i0 ≤ i := Nat.find_min' hex hai
        obtain ⟨w, y, hwy, -, hwk⟩ := ih i0 (by omega) u hi0
          (fun i' hi' => Nat.find_min hex hi') hu0
        have hwv : w = v := by
          apply vpath_inj t
          have := hx.symm.trans hwy
          exact (List.append_inj this.symm (by simpa using congrArg List.length this.symm)).1
        subst hwv
        rcases hwk with h | ⟨i', hi', h⟩
        · exact hroot h
        · exact hfirst i' (by omega) h

theorem knownBy_mono {π : Equiv.Perm (Fin t.shape.size)} {u : Fin t.shape.size} {j j' : ℕ}
    (h : KnownBy (treeGraph t.shape) (root0 t) tr π u j) (hj : j ≤ j') :
    KnownBy (treeGraph t.shape) (root0 t) tr π u j' := by
  rcases h with h | ⟨i, hi, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, by omega, h⟩

theorem ancestor_known (hL : LocalAlg (treeGraph t.shape) (root0 t) tr)
    (π : Equiv.Perm (Fin t.shape.size)) : ∀ j v, AnsAt (treeGraph t.shape) (root0 t) tr π j v →
    ∀ w, vpath t w <+: vpath t v → w ≠ v → KnownBy (treeGraph t.shape) (root0 t) tr π w j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro v hv w hw hwv
  classical
  have hex : ∃ i, AnsAt (treeGraph t.shape) (root0 t) tr π i v := ⟨j, hv⟩
  let j0 := Nat.find hex
  have hj0 : AnsAt (treeGraph t.shape) (root0 t) tr π j0 v := Nat.find_spec hex
  have hj0le : j0 ≤ j := Nat.find_min' hex hv
  by_cases hr : v = root0 t
  · rw [hr, vpath_root0] at hw
    have : w = root0 t := (eq_root0_iff t w).2 (List.prefix_nil.1 hw)
    exact Or.inl this
  obtain ⟨u, x, hux, -, huk⟩ := first_ans_parent t tr hL π j0 v hj0
    (fun i hi => Nat.find_min hex hi) hr
  have hw' : vpath t w <+: vpath t u := by
    rw [hux, List.prefix_concat_iff] at hw
    rcases hw with h | h
    · exact absurd (vpath_inj t (h.trans hux.symm)) hwv
    · exact h
  by_cases hwu : w = u
  · subst hwu; exact knownBy_mono t tr huk hj0le
  rcases huk with h | ⟨i, hi, h⟩
  · rw [h, vpath_root0] at hw'
    exact Or.inl ((eq_root0_iff t w).2 (List.prefix_nil.1 hw'))
  · exact knownBy_mono t tr (ih i (by omega) u h w hw' hwu) (by omega)

end Loc
end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section Abs
variable (t : RT) (tr : Fin t.shape.size → ProbeTree (Fin t.shape.size × ℕ) (Fin t.shape.size) Bool)

def FirstIn (π : Equiv.Perm (Fin t.shape.size)) (S : Fin t.shape.size → Prop) (j : ℕ)
    (v : Fin t.shape.size) : Prop :=
  AnsAt (treeGraph t.shape) (root0 t) tr π j v ∧ S v ∧
    ∀ i < j, ∀ w, S w → ¬ AnsAt (treeGraph t.shape) (root0 t) tr π i w

theorem ansAt_unique {π : Equiv.Perm (Fin t.shape.size)} {j : ℕ} {v v' : Fin t.shape.size}
    (h : AnsAt (treeGraph t.shape) (root0 t) tr π j v)
    (h' : AnsAt (treeGraph t.shape) (root0 t) tr π j v') : v = v' := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', rfl⟩ := h'
  rw [he] at he'; cases he'; rfl

theorem firstIn_unique {π : Equiv.Perm (Fin t.shape.size)} {S : Fin t.shape.size → Prop}
    {j j' : ℕ} {v v' : Fin t.shape.size}
    (h : FirstIn t tr π S j v) (h' : FirstIn t tr π S j' v') : j = j' ∧ v = v' := by
  have hj : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd h.1 (h'.2.2 j hlt v h.2.1)
    · exact heq
    · exact absurd h'.1 (h.2.2 j' hgt v' h'.2.1)
  subst hj
  exact ⟨rfl, ansAt_unique t tr h.1 h'.1⟩

variable (Lev : ℕ → Fin t.shape.size → Prop) (Leaf1 : Fin t.shape.size → Prop)

def Xex (s : ℕ) (π : Equiv.Perm (Fin t.shape.size)) : Prop := ∃ j v, FirstIn t tr π (Lev s) j v

def XLeaf (s : ℕ) (π : Equiv.Perm (Fin t.shape.size)) : Prop :=
  ∃ j v, FirstIn t tr π (Lev s) j v ∧ Leaf1 v

def Pat (T : ℕ) (σ : ℕ → Bool) (π : Equiv.Perm (Fin t.shape.size)) : Prop :=
  ∀ s < T, Xex t tr Lev s π ∧ (XLeaf t tr Lev Leaf1 s π ↔ σ s = true)

theorem good_upto (hL : LocalAlg (treeGraph t.shape) (root0 t) tr)
    (hne : ∀ s v, Lev s v → v ≠ root0 t) (φ : Equiv.Perm (Fin t.shape.size)) (T : ℕ)
    (H1 : ∀ u, ¬ Good (treeGraph t.shape) φ u →
      ∃ w, Lev T w ∧ (w = u ∨ ∃ x, vpath t u = vpath t w ++ [x]))
    {π : Equiv.Perm (Fin t.shape.size)} {j : ℕ} {v : Fin t.shape.size}
    (hv : FirstIn t tr π (Lev T) j v) :
    ∀ i ≤ j, ∀ u, AddrAt (treeGraph t.shape) (root0 t) tr π i u → Good (treeGraph t.shape) φ u := by
  intro i hi u hu
  by_contra hbad
  obtain ⟨w, hw, hwu⟩ := H1 u hbad
  have hk := addr_known _ _ _ hL hu
  rcases hk with hr | ⟨i', hi', ha⟩
  · rcases hwu with rfl | ⟨x, hx⟩
    · exact hne T w hw hr
    · rw [hr, vpath_root0] at hx; simp at hx
  · rcases hwu with rfl | ⟨x, hx⟩
    · exact hv.2.2 i' (by omega) w hw ha
    · have := ancestor_known t tr hL π i' u ha w ⟨[x], hx.symm⟩
        (by intro h; rw [h] at hx; simp at hx)
      rcases this with hr | ⟨i'', hi'', ha'⟩
      · exact hne T w hw hr
      · exact hv.2.2 i'' (by omega) w hw ha'

theorem ansAt_mul (φ : Equiv.Perm (Fin t.shape.size)) (hinv : ∀ v, φ (φ v) = v)
    {π : Equiv.Perm (Fin t.shape.size)} {i : ℕ}
    (heq : (trans (treeGraph t.shape) (root0 t) tr (π * φ))[i]? =
      (trans (treeGraph t.shape) (root0 t) tr π)[i]?) (w : Fin t.shape.size) :
    AnsAt (treeGraph t.shape) (root0 t) tr (π * φ) i w ↔
      AnsAt (treeGraph t.shape) (root0 t) tr π i (φ w) := by
  have hs : ∀ y, φ.symm y = φ y := fun y => by
    apply φ.injective; rw [Equiv.apply_symm_apply, hinv]
  have e1 : ∀ y, (π * φ).symm y = φ (π.symm y) := by
    intro y; apply (π * φ).injective; simp [Equiv.Perm.mul_apply, hinv]
  unfold AnsAt
  rw [heq]
  constructor
  · rintro ⟨e, he, hw⟩; refine ⟨e, he, ?_⟩; rw [← hw, e1, hinv]
  · rintro ⟨e, he, hw⟩; refine ⟨e, he, ?_⟩; rw [e1, hw, hinv]

theorem exists_firstIn {π : Equiv.Perm (Fin t.shape.size)} {S : Fin t.shape.size → Prop}
    {i : ℕ} {w : Fin t.shape.size} (hw : S w)
    (ha : AnsAt (treeGraph t.shape) (root0 t) tr π i w) :
    ∃ j v, FirstIn t tr π S j v ∧ j ≤ i := by
  classical
  have hex : ∃ i, ∃ w, S w ∧ AnsAt (treeGraph t.shape) (root0 t) tr π i w := ⟨i, w, hw, ha⟩
  obtain ⟨v, hvS, hva⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, v, ⟨hva, hvS, ?_⟩, Nat.find_min' hex ⟨w, hw, ha⟩⟩
  intro i' hi' w' hw' ha'
  exact Nat.find_min hex hi' ⟨w', hw', ha'⟩

theorem firstIn_lt (hL : LocalAlg (treeGraph t.shape) (root0 t) tr)
    (hne : ∀ s v, Lev s v → v ≠ root0 t)
    (hpre : ∀ s T v, s < T → Lev T v → ∃ w, Lev s w ∧ vpath t w <+: vpath t v ∧ w ≠ v)
    {π : Equiv.Perm (Fin t.shape.size)} {s T j : ℕ} {v : Fin t.shape.size} (hsT : s < T)
    (hv : FirstIn t tr π (Lev T) j v) : ∃ j' v', FirstIn t tr π (Lev s) j' v' ∧ j' < j := by
  obtain ⟨w, hw, hwv, hne'⟩ := hpre s T v hsT hv.2.1
  rcases ancestor_known t tr hL π j v hv.1 w hwv hne' with hr | ⟨i, hi, ha⟩
  · exact absurd hr (hne s w hw)
  · obtain ⟨j', v', h1, h2⟩ := exists_firstIn t tr hw ha
    exact ⟨j', v', h1, by omega⟩

theorem transfer (hL : LocalAlg (treeGraph t.shape) (root0 t) tr)
    (hne : ∀ s v, Lev s v → v ≠ root0 t)
    (hpre : ∀ s T v, s < T → Lev T v → ∃ w, Lev s w ∧ vpath t w <+: vpath t v ∧ w ≠ v)
    (E : Equiv.Perm (Fin t.shape.size) → Prop) (φ : Equiv.Perm (Fin t.shape.size))
    (hE : ∀ π, E π → E (π * φ)) (hinv : ∀ v, φ (φ v) = v) (hr : φ (root0 t) = root0 t)
    (T : ℕ) (σ : ℕ → Bool)
    (H1 : ∀ u, ¬ Good (treeGraph t.shape) φ u →
      ∃ w, Lev T w ∧ (w = u ∨ ∃ x, vpath t u = vpath t w ++ [x]))
    (H2 : ∀ s ≤ T, ∀ w, Lev s w → Lev s (φ w))
    (H3 : ∀ s < T, ∀ w, Lev s w → Leaf1 w → Leaf1 (φ w))
    (U U' : Fin t.shape.size → Prop) (H4 : ∀ w, Lev T w → U w → U' (φ w))
    (π : Equiv.Perm (Fin t.shape.size))
    (h : E π ∧ Pat t tr Lev Leaf1 T σ π ∧ ∃ j v, FirstIn t tr π (Lev T) j v ∧ U v) :
    E (π * φ) ∧ Pat t tr Lev Leaf1 T σ (π * φ) ∧ ∃ j v, FirstIn t tr (π * φ) (Lev T) j v ∧ U' v := by
  obtain ⟨hE0, hP, j, v, hv, hU⟩ := h
  have hg := good_upto t tr Lev hL hne φ T H1 hv
  have heq : ∀ i ≤ j, (trans (treeGraph t.shape) (root0 t) tr (π * φ))[i]? =
      (trans (treeGraph t.shape) (root0 t) tr π)[i]? :=
    fun i hi => trans_mul_getElem _ _ _ hr π j hg hi
  have hA : ∀ S : Fin t.shape.size → Prop, (∀ w, S w → S (φ w)) → ∀ j' ≤ j, ∀ v',
      FirstIn t tr π S j' v' → FirstIn t tr (π * φ) S j' (φ v') := by
    intro S hS j' hj' v' hv'
    refine ⟨?_, hS _ hv'.2.1, ?_⟩
    · rw [ansAt_mul t tr φ hinv (heq j' hj'), hinv]; exact hv'.1
    · intro i hi w hw ha
      rw [ansAt_mul t tr φ hinv (heq i (by omega))] at ha
      exact hv'.2.2 i hi (φ w) (hS w hw) ha
  refine ⟨hE π hE0, ?_, j, φ v, hA _ (H2 T le_rfl) j le_rfl v hv, H4 v hv.2.1 hU⟩
  intro s hs
  obtain ⟨⟨js, vs, hvs⟩, hleaf⟩ := hP s hs
  obtain ⟨j'', v'', h'', hlt⟩ := firstIn_lt t tr Lev hL hne hpre hs hv
  obtain ⟨rfl, rfl⟩ := firstIn_unique t tr hvs h''
  have hφs := hA _ (H2 s (by omega)) js (by omega) vs hvs
  refine ⟨⟨js, φ vs, hφs⟩, ?_⟩
  rw [← hleaf]
  constructor
  · rintro ⟨j1, v1, h1, hl1⟩
    obtain ⟨rfl, rfl⟩ := firstIn_unique t tr hφs h1
    refine ⟨js, vs, hvs, ?_⟩
    have := H3 s hs (φ vs) (H2 s (by omega) vs hvs.2.1) hl1
    rwa [hinv] at this
  · rintro ⟨j1, v1, h1, hl1⟩
    obtain ⟨rfl, rfl⟩ := firstIn_unique t tr hvs h1
    exact ⟨js, φ vs, hφs, H3 s hs vs hvs.2.1 hl1⟩

theorem perm_mul_invol (φ π : Equiv.Perm (Fin t.shape.size)) (hinv : ∀ v, φ (φ v) = v) :
    π * φ * φ = π := by
  ext v; simp [Equiv.Perm.mul_apply, hinv]

theorem card_swap_eq (P Q : Equiv.Perm (Fin t.shape.size) → Prop) [DecidablePred P] [DecidablePred Q]
    (φ : Equiv.Perm (Fin t.shape.size)) (hinv : ∀ v, φ (φ v) = v)
    (hPQ : ∀ π, P π → Q (π * φ)) (hQP : ∀ π, Q π → P (π * φ)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  apply Finset.card_bij' (fun π _ => π * φ) (fun π _ => π * φ)
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hPQ π hπ
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hQP π hπ
  · intro π _; exact perm_mul_invol t φ π hinv
  · intro π _; exact perm_mul_invol t φ π hinv

open Classical in

theorem key_count (hL : LocalAlg (treeGraph t.shape) (root0 t) tr)
    (hne : ∀ s v, Lev s v → v ≠ root0 t)
    (hpre : ∀ s T v, s < T → Lev T v → ∃ w, Lev s w ∧ vpath t w <+: vpath t v ∧ w ≠ v)
    (E : Equiv.Perm (Fin t.shape.size) → Prop) (T : ℕ) (σ : ℕ → Bool)
    (cl par : Fin t.shape.size → Fin t.shape.size) (Cs : Finset (Fin t.shape.size))
    (isMain : Fin t.shape.size → Prop) (mk sd : ℕ) (hmk : 1 ≤ mk) (hsd : 1 ≤ sd)
    (P1 : ∀ v, Lev T v → cl v ∈ Cs) (P2 : ∀ v, Lev T v → (Leaf1 v ↔ ¬ isMain (cl v)))
    (P3 : ∀ c ∈ Cs, (Cs.filter fun c' => par c' = par c ∧ isMain c').card = mk ∧
      (Cs.filter fun c' => par c' = par c ∧ ¬ isMain c').card = sd)
    (P4 : ∀ c ∈ Cs, ∀ c' ∈ Cs, par c' = par c → isMain c → ¬ isMain c' →
      ∃ φ : Equiv.Perm (Fin t.shape.size), (∀ v, φ (φ v) = v) ∧ φ (root0 t) = root0 t ∧
        (∀ π, E π → E (π * φ)) ∧
        (∀ u, ¬ Good (treeGraph t.shape) φ u →
          ∃ w, Lev T w ∧ (w = u ∨ ∃ x, vpath t u = vpath t w ++ [x])) ∧
        (∀ s ≤ T, ∀ w, Lev s w → Lev s (φ w)) ∧
        (∀ s < T, ∀ w, Lev s w → Leaf1 w → Leaf1 (φ w)) ∧
        (∀ w, Lev T w → cl w = c → cl (φ w) = c') ∧
        (∀ w, Lev T w → cl w = c' → cl (φ w) = c)) :
    ((Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π ∧
        ¬ XLeaf t tr Lev Leaf1 T π).card : ℝ) * (mk + sd) ≤
      mk * (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π).card := by

  let F : Fin t.shape.size → ℕ := fun c => (Finset.univ.filter fun π =>
    E π ∧ Pat t tr Lev Leaf1 T σ π ∧ ∃ j v, FirstIn t tr π (Lev T) j v ∧ cl v = c).card

  let g : Equiv.Perm (Fin t.shape.size) → Fin t.shape.size := fun π =>
    if h : Xex t tr Lev T π then cl (Classical.choose (Classical.choose_spec h)) else root0 t
  have hg : ∀ π j v, FirstIn t tr π (Lev T) j v → g π = cl v := by
    intro π j v hv
    have h : Xex t tr Lev T π := ⟨j, v, hv⟩
    simp only [g, dif_pos h]
    have hs := Classical.choose_spec (Classical.choose_spec h)
    rw [(firstIn_unique t tr hs hv).2]
  have hsplit : ∀ R : Equiv.Perm (Fin t.shape.size) → Prop, ∀ _ : DecidablePred R,
      ∀ C' : Finset (Fin t.shape.size),
      (∀ π, R π → Xex t tr Lev T π ∧ g π ∈ C') →
      (Finset.univ.filter R).card = ∑ c ∈ C', (Finset.univ.filter fun π => R π ∧ g π = c).card := by
    intro R _ C' hR
    have hmem : ∀ π ∈ Finset.univ.filter R, g π ∈ C' := by
      intro π hπ; exact (hR π (Finset.mem_filter.1 hπ).2).2
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    apply Finset.sum_congr rfl; intro c _; rw [Finset.filter_filter]
  have hF : ∀ c, (Finset.univ.filter fun π => (E π ∧ Pat t tr Lev Leaf1 T σ π ∧
      Xex t tr Lev T π) ∧ g π = c).card = F c := by
    intro c; congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, j, v, hv⟩, h3⟩; exact ⟨h1, h2, j, v, hv, by rw [← hg π j v hv, h3]⟩
    · rintro ⟨h1, h2, j, v, hv, h3⟩; exact ⟨⟨h1, h2, j, v, hv⟩, by rw [hg π j v hv, h3]⟩
  have htot : (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧
      Xex t tr Lev T π).card = ∑ c ∈ Cs, F c := by
    refine (hsplit _ _ Cs ?_).trans ?_
    · rintro π ⟨-, -, j, v, hv⟩; exact ⟨⟨j, v, hv⟩, by rw [hg π j v hv]; exact P1 v hv.2.1⟩
    · exact Finset.sum_congr rfl (fun c _ => hF c)
  have hmain : (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π ∧
      ¬ XLeaf t tr Lev Leaf1 T π).card = ∑ c ∈ Cs.filter isMain, F c := by
    refine (hsplit _ _ (Cs.filter isMain) ?_).trans ?_
    · rintro π ⟨-, -, ⟨j, v, hv⟩, hnl⟩
      refine ⟨⟨j, v, hv⟩, ?_⟩
      rw [hg π j v hv]
      simp only [Finset.mem_filter]
      refine ⟨P1 v hv.2.1, ?_⟩
      by_contra hm
      exact hnl ⟨j, v, hv, (P2 v hv.2.1).2 hm⟩
    · apply Finset.sum_congr rfl
      intro c hc
      rw [← hF c]; congr 1; ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · rintro ⟨⟨h1, h2, h3, -⟩, h5⟩; exact ⟨⟨h1, h2, h3⟩, h5⟩
      · rintro ⟨⟨h1, h2, j, v, hv⟩, h5⟩
        refine ⟨⟨h1, h2, ⟨j, v, hv⟩, ?_⟩, h5⟩
        rintro ⟨j', v', hv', hl⟩
        obtain ⟨rfl, rfl⟩ := firstIn_unique t tr hv hv'
        rw [hg π j v hv] at h5
        exact (P2 v hv.2.1).1 hl (h5 ▸ hc.2)

  have heqF : ∀ c ∈ Cs, ∀ c' ∈ Cs, par c' = par c → isMain c → ¬ isMain c' → F c = F c' := by
    intro c hc c' hc' hp hm hm'
    obtain ⟨φ, hinv, hr, hE, H1, H2, H3, H4, H4'⟩ := P4 c hc c' hc' hp hm hm'
    apply card_swap_eq t _ _ φ hinv
    · intro π hπ
      exact transfer t tr Lev Leaf1 hL hne hpre E φ hE hinv hr T σ H1 H2 H3
        (fun v => cl v = c) (fun v => cl v = c') H4 π hπ
    · intro π hπ
      exact transfer t tr Lev Leaf1 hL hne hpre E φ hE hinv hr T σ H1 H2 H3
        (fun v => cl v = c') (fun v => cl v = c) H4' π hπ
  have hclass : ∀ c ∈ Cs, isMain c → ∀ c'' ∈ Cs, par c'' = par c → F c'' = F c := by
    intro c hc hm c'' hc'' hp
    by_cases hm'' : isMain c''
    · obtain ⟨d, hd⟩ : (Cs.filter fun c' => par c' = par c ∧ ¬ isMain c').Nonempty := by
        rw [← Finset.card_pos, (P3 c hc).2]; omega
      simp only [Finset.mem_filter] at hd
      rw [heqF c'' hc'' d hd.1 (by rw [hd.2.1, hp]) hm'' hd.2.2,
        heqF c hc d hd.1 hd.2.1 hm hd.2.2]
    · exact (heqF c hc c'' hc'' hp hm hm'').symm
  rw [htot, hmain]
  have key : ∑ c ∈ Cs.filter isMain, F c * (mk + sd) = ∑ c'' ∈ Cs, F c'' * mk := by
    have h1 : ∀ c ∈ Cs.filter isMain, F c * (mk + sd) =
        ∑ c'' ∈ Cs.filter (fun c'' => par c'' = par c), F c'' := by
      intro c hc
      simp only [Finset.mem_filter] at hc
      rw [Finset.sum_congr rfl (fun c'' hc'' => hclass c hc.1 hc.2 c''
        (Finset.mem_filter.1 hc'').1 (Finset.mem_filter.1 hc'').2)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have := P3 c hc.1
      rw [← this.1, ← this.2, ← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2.2 h1.2
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm' (t' := Cs) (s' := fun c'' => Cs.filter (fun x => par x = par c'' ∧ isMain x))]
    · apply Finset.sum_congr rfl; intro c'' hc''
      rw [Finset.sum_const, smul_eq_mul, (P3 c'' hc'').1, mul_comm]
    · intro x y; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hx, hm⟩, hy, hp⟩; exact ⟨⟨hx, hp.symm, hm⟩, hy⟩
      · rintro ⟨⟨hx, hp, hm⟩, hy⟩; exact ⟨⟨hx, hm⟩, hy, hp.symm⟩
  have key' : ((∑ c ∈ Cs.filter isMain, F c : ℕ) : ℝ) * (mk + sd) =
      mk * ((∑ c ∈ Cs, F c : ℕ) : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) key
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] at this
    rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _; ring
  exact le_of_eq key'

open Classical in

theorem pattern_bound (E : Equiv.Perm (Fin t.shape.size) → Prop)
    (Ent : Equiv.Perm (Fin t.shape.size) → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ)
    (hEnt : ∀ T π, Xex t tr Lev T π → Ent π)
    (hkey : ∀ T < L, ∀ σ : ℕ → Bool,
      ((Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π ∧
        ¬ XLeaf t tr Lev Leaf1 T π).card : ℝ) ≤
      ρ * (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π).card)
    (σ : ℕ → Bool) : ∀ T ≤ L,
    ((Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Ent π).card : ℝ) ≤
      ρ ^ ((Finset.range T).filter fun i => σ i = false).card *
        (Finset.univ.filter fun π => E π ∧ Ent π).card := by
  intro T
  induction T with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    apply le_of_eq; congr 2; ext π; simp [Pat]
  | succ T ih =>
    intro hT
    have hsplit : ∀ π, (E π ∧ Pat t tr Lev Leaf1 (T + 1) σ π ∧ Ent π) ↔
        (E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π) ∧
          (XLeaf t tr Lev Leaf1 T π ↔ σ T = true) := by
      intro π
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨⟨h1, fun s hs => h2 s (by omega), (h2 T (by omega)).1⟩, (h2 T (by omega)).2⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨h1, fun s hs => ?_, hEnt T π h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
        · exact h2 s hs
        · exact ⟨h3, h4⟩
    have hle : ((Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧
        Xex t tr Lev T π).card : ℝ) ≤
        (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Ent π).card := by
      exact_mod_cast Finset.card_le_card (fun π hπ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        exact ⟨hπ.1, hπ.2.1, hEnt T π hπ.2.2⟩)
    have ih' := ih (by omega)
    have hrange : (Finset.range (T + 1)).filter (fun i => σ i = false) =
        if σ T = false then insert T ((Finset.range T).filter fun i => σ i = false)
        else (Finset.range T).filter fun i => σ i = false := by
      rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : T ∉ (Finset.range T).filter (fun i => σ i = false) := by simp
    have hcnt0 : ∀ c : ℝ, 0 ≤ c → c ≤ c := fun c _ => le_rfl
    cases hσ : σ T with
    | false =>
      have e : (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 (T + 1) σ π ∧ Ent π) =
          (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π ∧
            ¬ XLeaf t tr Lev Leaf1 T π) := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsplit, hσ]
        simp only [Bool.false_eq_true, iff_false]; tauto
      rw [e, hrange, if_pos hσ, Finset.card_insert_of_notMem hnotmem, pow_succ]
      calc _ ≤ ρ * _ := hkey T (by omega) σ
        _ ≤ ρ * (ρ ^ ((Finset.range T).filter fun i => σ i = false).card *
              (Finset.univ.filter fun π => E π ∧ Ent π).card) :=
            mul_le_mul_of_nonneg_left (hle.trans ih') hρ
        _ = _ := by ring
    | true =>
      rw [hrange, if_neg (by simp [hσ])]
      refine le_trans ?_ (hle.trans ih')
      exact_mod_cast Finset.card_le_card (fun π hπ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsplit] at hπ ⊢
        exact hπ.1)

open Classical in

theorem chain_bound (E : Equiv.Perm (Fin t.shape.size) → Prop)
    (Ent : Equiv.Perm (Fin t.shape.size) → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ)
    (hL1 : 1 ≤ L)
    (hEnt : ∀ T π, Xex t tr Lev T π → Ent π)
    (hkey : ∀ T < L, ∀ σ : ℕ → Bool,
      ((Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π ∧
        ¬ XLeaf t tr Lev Leaf1 T π).card : ℝ) ≤
      ρ * (Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 T σ π ∧ Xex t tr Lev T π).card) :
    ((Finset.univ.filter fun π => E π ∧ (∀ T < L, Xex t tr Lev T π) ∧
        (∀ s s', s < L → s' < L → XLeaf t tr Lev Leaf1 s π → XLeaf t tr Lev Leaf1 s' π → s = s')).card
        : ℝ) ≤ (L + 1) * ρ ^ (L - 1) * (Finset.univ.filter fun π => E π ∧ Ent π).card := by
  set C := ((Finset.univ.filter fun π => E π ∧ Ent π).card : ℝ)
  have hC : 0 ≤ C := by positivity
  let σs : Option ℕ → ℕ → Bool := fun o i => match o with
    | none => false
    | some s => decide (i = s)
  have hsub : (Finset.univ.filter fun π => E π ∧ (∀ T < L, Xex t tr Lev T π) ∧
      (∀ s s', s < L → s' < L → XLeaf t tr Lev Leaf1 s π → XLeaf t tr Lev Leaf1 s' π → s = s')) ⊆
      (insert none ((Finset.range L).image some)).biUnion
        (fun o => Finset.univ.filter fun π => E π ∧ Pat t tr Lev Leaf1 L (σs o) π ∧ Ent π) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨hE, hX, hU⟩ := hπ
    have hEn : Ent π := hEnt 0 π (hX 0 (by omega))
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hex : ∃ s < L, XLeaf t tr Lev Leaf1 s π
    · obtain ⟨s, hs, hls⟩ := hex
      refine ⟨some s, Or.inr ⟨s, hs, rfl⟩, hE, fun i hi => ⟨hX i hi, ?_⟩, hEn⟩
      simp only [σs, decide_eq_true_eq]
      constructor
      · intro hli; exact hU i s hi hs hli hls
      · rintro rfl; exact hls
    · push Not at hex
      refine ⟨none, Or.inl rfl, hE, fun i hi => ⟨hX i hi, ?_⟩, hEn⟩
      simp only [σs, Bool.false_eq_true, iff_false]
      exact hex i hi
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hb := fun o => pattern_bound t tr Lev Leaf1 E Ent ρ hρ hρ1 L hEnt hkey (σs o) L le_rfl
  calc _ ≤ ((∑ o ∈ insert none ((Finset.range L).image some), (Finset.univ.filter fun π =>
          E π ∧ Pat t tr Lev Leaf1 L (σs o) π ∧ Ent π).card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ o ∈ insert none ((Finset.range L).image some),
          ρ ^ ((Finset.range L).filter fun i => σs o i = false).card * C := by
        push_cast; exact Finset.sum_le_sum (fun o _ => hb o)
    _ ≤ ∑ o ∈ insert none ((Finset.range L).image some), ρ ^ (L - 1) * C := by
        apply Finset.sum_le_sum
        intro o ho
        apply mul_le_mul_of_nonneg_right _ hC
        apply pow_le_pow_of_le_one hρ hρ1
        cases o with
        | none => simp [σs]
        | some s =>
          have : ((Finset.range L).filter fun i => σs (some s) i = false) ⊇
              (Finset.range L).erase s := by
            intro i hi
            simp only [Finset.mem_erase, Finset.mem_range] at hi
            simp [σs, hi.1, hi.2]
          have h2 := Finset.card_le_card this
          rw [Finset.card_erase_of_mem] at h2
          · simpa using h2
          · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ho
            rcases ho with h | ⟨s', hs', h⟩
            · cases h
            · cases h; simpa using hs'
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (insert none ((Finset.range L).image some)).card ≤ L + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          simpa using Finset.card_image_le (s := Finset.range L) (f := some)
        have h3 : (0 : ℝ) ≤ ρ ^ (L - 1) * C := by positivity
        calc ((insert none ((Finset.range L).image some)).card : ℝ) * (ρ ^ (L - 1) * C)
            ≤ (L + 1 : ℝ) * (ρ ^ (L - 1) * C) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast this) h3
          _ = _ := by ring

end Abs
end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section Concrete
variable (n : ℕ)

noncomputable def top : RT := ssRT n (Nat.sqrt n)
def mm (j : ℕ) : ℕ := degree n j - 1
def MainL (b : ℕ) (q : List ℕ) : Prop := ∀ x ∈ q, x < b
def IsDecI (k x : ℕ) : Prop :=
  mm n k + (k - 2) * Nat.sqrt n ≤ x ∧ x < mm n k + (k - 1) * Nat.sqrt n

def SkelRel (k : ℕ) (q : List ℕ) : Prop :=
  (MainL (mm n k) q ∧ q.length ≤ depth n k) ∨
  ∃ q0 x q1, q = q0 ++ x :: q1 ∧ MainL (mm n k) q0 ∧ q0.length < depth n k ∧ IsDecI n k x ∧
    MainL (mm n (k - 1)) q1 ∧ q1.length ≤ depth n (k - 1)

def CopyAt (k : ℕ) (p0 : List ℕ) : Prop :=
  ∃ b, (top n).sub p0 = some (pdRT b (mm n k) (atts n k) (depth n k))

def LevS (k : ℕ) (p0 : List ℕ) (T : ℕ) (v : Fin (top n).shape.size) : Prop :=
  ∃ q, vpath (top n) v = p0 ++ q ∧ SkelRel n k q ∧ q.length = depth n (k - 1) + T + 1

def Leaf1S (k : ℕ) (p0 : List ℕ) (v : Fin (top n).shape.size) : Prop :=
  ∃ q0 x q1, vpath (top n) v = p0 ++ (q0 ++ x :: q1) ∧ MainL (mm n k) q0 ∧
    q0.length < depth n k ∧ IsDecI n k x ∧ MainL (mm n (k - 1)) q1 ∧ q1.length = depth n (k - 1)

def Leaf0S (k : ℕ) (p0 : List ℕ) (v : Fin (top n).shape.size) : Prop :=
  ∃ q, vpath (top n) v = p0 ++ q ∧ MainL (mm n k) q ∧ q.length = depth n k

noncomputable def DecV (k : ℕ) (p0 : List ℕ) : Finset (Fin (top n).shape.size) := by
  classical
  exact Finset.univ.filter fun v => ∃ q0 x, vpath (top n) v = p0 ++ (q0 ++ [x]) ∧
    MainL (mm n k) q0 ∧ q0.length < depth n k ∧ IsDecI n k x

def InvD (p0 : List ℕ) (E : Equiv.Perm (Fin (top n).shape.size) → Prop) : Prop :=
  ∀ φ : Equiv.Perm (Fin (top n).shape.size),
    (∀ v, ¬ (p0 <+: vpath (top n) v ∧ vpath (top n) v ≠ p0) → φ v = v) →
    ∀ π, E π → E (π * φ)

def Qb (k : ℕ) : ℕ := 4 * n * 2 ^ k
noncomputable def rhoK (k : ℕ) : ℝ := (mm n k : ℝ) / (mm n k + Nat.sqrt n)
noncomputable def Lk (k : ℕ) : ℕ := depth n k - depth n (k - 1)

noncomputable def Bb : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => ((Lk n (k + 2) : ℝ) + 1) * rhoK n (k + 2) ^ (Lk n (k + 2) - 1) + Qb n (k + 2) * Bb (k + 1)

structure Params : Prop where
  sq : Nat.sqrt n * Nat.sqrt n = n
  two_le : 2 ≤ Nat.sqrt n
  base : Qb n 1 ≤ depth n 1
  step : ∀ k, 2 ≤ k → k ≤ Nat.sqrt n → depth n (k - 1) + 1 ≤ depth n k

end Concrete

section PD
variable {b : Bool} {br : ℕ} {atts' : List RT}

theorem pd_sub_main {h i : ℕ} (p : List ℕ) (hi : i < br) :
    (pdRT b br atts' (h + 1)).sub (i :: p) = (pdRT b br atts' h).sub p := by
  rw [pdRT_succ, sub_cons_of_lt _ _ _ _ (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  simp

theorem pd_sub_att {h i : ℕ} (p : List ℕ) (hi1 : br ≤ i) (hi2 : i < br + atts'.length) :
    (pdRT b br atts' (h + 1)).sub (i :: p) = (atts'[i - br]'(by omega)).sub p := by
  rw [pdRT_succ, sub_cons_of_lt _ _ _ _ (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  simp

theorem pd_sub_big {h i : ℕ} (p : List ℕ) (hi : br + atts'.length ≤ i) :
    (pdRT b br atts' (h + 1)).sub (i :: p) = none := by
  rw [pdRT_succ, sub_cons_of_ge _ _ _ _ (by simp; omega)]

theorem pd_zero_sub_cons (i : ℕ) (p : List ℕ) : (pdRT b br atts' 0).sub (i :: p) = none := by
  rw [pdRT_zero, sub_cons_of_ge _ _ _ _ (by simp)]

theorem pd_sub_mainpath (q : List ℕ) (hq : MainL br q) {h : ℕ} (hl : q.length ≤ h) :
    (pdRT b br atts' h).sub q = some (pdRT b br atts' (h - q.length)) := by
  induction q generalizing h with
  | nil => simp [sub_nil]
  | cons i q ih =>
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp at hl; omega⟩
    rw [pd_sub_main _ (hq i (by simp))]
    rw [ih (fun x hx => hq x (by simp [hx])) (by simp at hl; omega)]
    simp

theorem pd_sub_append_main (q0 r : List ℕ) (hq : MainL br q0) {h : ℕ} (hl : q0.length ≤ h) :
    (pdRT b br atts' h).sub (q0 ++ r) = (pdRT b br atts' (h - q0.length)).sub r := by
  rw [sub_append, pd_sub_mainpath q0 hq hl]; rfl

theorem pd_valid_cases {q : List ℕ} {h : ℕ} (hv : (pdRT b br atts' h).Valid q) :
    (MainL br q ∧ q.length ≤ h) ∨ ∃ q0 i r, q = q0 ++ i :: r ∧ MainL br q0 ∧ q0.length < h ∧
      ∃ hi : br ≤ i ∧ i < br + atts'.length,
        (atts'[i - br]'(by have := hi.1; have := hi.2; omega)).Valid r := by
  induction q generalizing h with
  | nil => left; exact ⟨fun x hx => by simp at hx, by simp⟩
  | cons i q ih =>
    cases h with
    | zero => exfalso; unfold Valid at hv; rw [pd_zero_sub_cons] at hv; simp at hv
    | succ h =>
      by_cases hi : i < br
      · have hv' : (pdRT b br atts' h).Valid q := by unfold Valid at hv ⊢; rwa [pd_sub_main _ hi] at hv
        rcases ih hv' with ⟨hm, hl⟩ | ⟨q0, j, r, rfl, hm, hl, hj, hr⟩
        · left; refine ⟨fun x hx => ?_, by simp; omega⟩
          simp at hx; rcases hx with rfl | hx; exact hi; exact hm x hx
        · right; refine ⟨i :: q0, j, r, rfl, fun x hx => ?_, by simp; omega, hj, hr⟩
          simp at hx; rcases hx with rfl | hx; exact hi; exact hm x hx
      · by_cases hi2 : i < br + atts'.length
        · right
          refine ⟨[], i, q, rfl, fun x hx => by simp at hx, by simp, ⟨by omega, hi2⟩, ?_⟩
          unfold Valid at hv ⊢; rwa [pd_sub_att _ (by omega) hi2] at hv
        · exfalso; unfold Valid at hv; rw [pd_sub_big _ (by omega)] at hv; simp at hv

theorem pd_valid_mono {b' : Bool} {q : List ℕ} {h h' : ℕ} (hh : h ≤ h')
    (hv : (pdRT b br atts' h).Valid q) : (pdRT b' br atts' h').Valid q := by
  induction q generalizing h h' with
  | nil => exact valid_nil _
  | cons i q ih =>
    cases h with
    | zero => exfalso; unfold Valid at hv; rw [pd_zero_sub_cons] at hv; simp at hv
    | succ h =>
      obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h' - 1, by omega⟩
      by_cases hi : i < br
      · unfold Valid at hv ⊢
        rw [pd_sub_main _ hi] at hv; rw [pd_sub_main _ hi]
        exact ih (by omega) hv
      · by_cases hi2 : i < br + atts'.length
        · unfold Valid at hv ⊢
          rw [pd_sub_att _ (by omega) hi2] at hv; rw [pd_sub_att _ (by omega) hi2]; exact hv
        · exfalso; unfold Valid at hv; rw [pd_sub_big _ (by omega)] at hv; simp at hv

end PD

section SSS
variable {n : ℕ}

noncomputable def ssU (n j : ℕ) : RT := pdRT false (mm n j) (atts n j) (depth n j)

theorem atts_one : atts n 1 = [] := rfl

theorem atts_succ (k : ℕ) (hk : 1 ≤ k) :
    atts n (k + 1) = atts n k ++ List.replicate (Nat.sqrt n) (ssRT n k).unmark := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold atts
  simp only [Nat.add_sub_cancel]
  rw [ssList_succ, List.flatMap_append]
  simp

theorem unmark_mem_atts (k : ℕ) : ∀ t ∈ atts n k, t.unmark = t := by
  intro t ht
  unfold atts at ht
  simp only [List.mem_flatMap, List.mem_replicate] at ht
  obtain ⟨u, -, -, rfl⟩ := ht
  exact unmark_unmark u

theorem unmark_ssRT (k : ℕ) : (ssRT n k).unmark = ssU n k := by
  unfold ssRT ssU
  rw [unmark_pdRT]
  congr 1
  rw [List.map_congr_left (unmark_mem_atts k), List.map_id']

theorem atts_length (k : ℕ) : (atts n k).length = (k - 1) * Nat.sqrt n := by
  unfold atts
  rw [List.length_flatMap]
  simp [ssList_length]

theorem atts_dec (k : ℕ) (hk : 2 ≤ k) (c : ℕ) (hc : c < Nat.sqrt n) :
    ∃ h : (k - 2) * Nat.sqrt n + c < (atts n k).length,
      (atts n k)[(k - 2) * Nat.sqrt n + c] = ssU n (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e := atts_succ (n := n) (j + 1) (by omega)
  have hl := atts_length (n := n) (j + 1)
  simp only [Nat.add_sub_cancel] at hl
  refine ⟨by rw [atts_length]; simp only [show j + 2 - 1 = j + 1 by omega,
    show j + 2 - 2 = j by omega]; nlinarith, ?_⟩
  simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
  rw [List.getElem_of_eq e, List.getElem_append_right (by omega)]
  simp [hl, unmark_ssRT]

theorem mm_pred (hs : Nat.sqrt n * Nat.sqrt n = n) (k : ℕ) (hk : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) :
    mm n (k - 1) = mm n k + Nat.sqrt n := by
  unfold mm degree
  have h1 : k * Nat.sqrt n ≤ n := by
    have := Nat.mul_le_mul_right (Nat.sqrt n) hkK; omega
  have h2 : (k - 1) * Nat.sqrt n + Nat.sqrt n = k * Nat.sqrt n := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

theorem mm_pos (hs : Nat.sqrt n * Nat.sqrt n = n) (h2 : 2 ≤ Nat.sqrt n) (k : ℕ)
    (hkK : k ≤ Nat.sqrt n) : 1 ≤ mm n k := by
  unfold mm degree
  have h1 : k * Nat.sqrt n ≤ n := by
    have := Nat.mul_le_mul_right (Nat.sqrt n) hkK; omega
  have : 4 ≤ n := by nlinarith
  omega

theorem copy_sub_append {X : RT} {p0 : List ℕ} (h : (top n).sub p0 = some X) (q : List ℕ) :
    (top n).sub (p0 ++ q) = X.sub q := by
  rw [sub_append, h]; rfl

theorem copy_dec (hs : Nat.sqrt n * Nat.sqrt n = n) {k : ℕ} (hk : 2 ≤ k) (hkK : k ≤ Nat.sqrt n)
    {p0 : List ℕ} {b : Bool} (h : (top n).sub p0 = some (pdRT b (mm n k) (atts n k) (depth n k)))
    {q0 : List ℕ} {x : ℕ} (hq : MainL (mm n k) q0) (hl : q0.length < depth n k) (hx : IsDecI n k x) :
    (top n).sub (p0 ++ (q0 ++ [x])) = some (ssU n (k - 1)) := by
  rw [copy_sub_append h, pd_sub_append_main q0 [x] hq hl.le]
  obtain ⟨h', hh'⟩ : ∃ h', depth n k - q0.length = h' + 1 := ⟨depth n k - q0.length - 1, by omega⟩
  rw [hh']
  obtain ⟨hx1, hx2⟩ := hx
  have hal := atts_length (n := n) k
  have e1 : (k - 1) * Nat.sqrt n = (k - 2) * Nat.sqrt n + Nat.sqrt n := by
    rw [← Nat.succ_mul]; congr 1; omega
  obtain ⟨c, hc, rfl⟩ : ∃ c, c < Nat.sqrt n ∧ x = mm n k + ((k - 2) * Nat.sqrt n + c) :=
    ⟨x - mm n k - (k - 2) * Nat.sqrt n, by omega, by omega⟩
  rw [pd_sub_att [] (by omega) (by omega)]
  obtain ⟨hlt, hget⟩ := atts_dec (n := n) k hk c hc
  simp only [Nat.add_sub_cancel_left, hget, sub_nil]

end SSS

end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section Swap
variable (t : RT) (a : List ℕ) (i i' : ℕ) (ψ : List ℕ → List ℕ)

def InSrc (v : Fin t.shape.size) : Prop := ∃ r, vpath t v = a ++ [i'] ++ r
def InImg (v : Fin t.shape.size) : Prop :=
  ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t v = a ++ [i] ++ ψ r

variable (hS1 : ∀ r, t.Valid (a ++ [i'] ++ r) → t.Valid (a ++ [i] ++ ψ r))

theorem src_valid {v : Fin t.shape.size} {r : List ℕ} (h : vpath t v = a ++ [i'] ++ r) :
    t.Valid (a ++ [i'] ++ r) := h ▸ vpath_valid t v

open Classical in
noncomputable def swapF (v : Fin t.shape.size) : Fin t.shape.size :=
  if h : ∃ r, vpath t v = a ++ [i'] ++ r then
    vtx t (a ++ [i] ++ ψ (Classical.choose h)) (hS1 _ (src_valid t a i' (Classical.choose_spec h)))
  else if h' : ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t v = a ++ [i] ++ ψ r then
    vtx t (a ++ [i'] ++ Classical.choose h') (Classical.choose_spec h').1
  else v

variable {t a i i' ψ}

theorem vtx_congr {p q : List ℕ} (hp : t.Valid p) (hq : t.Valid q) (h : p = q) :
    vtx t p hp = vtx t q hq := by subst h; rfl

theorem swapF_src {v : Fin t.shape.size} {r : List ℕ} (hv : vpath t v = a ++ [i'] ++ r) :
    swapF t a i i' ψ hS1 v = vtx t (a ++ [i] ++ ψ r) (hS1 r (src_valid t a i' hv)) := by
  have h : ∃ r, vpath t v = a ++ [i'] ++ r := ⟨r, hv⟩
  unfold swapF
  rw [dif_pos h]
  apply vtx_congr
  have e := List.append_cancel_left ((Classical.choose_spec h).symm.trans hv)
  rw [e]

variable (hS2 : ∀ r r', t.Valid (a ++ [i'] ++ r) → t.Valid (a ++ [i'] ++ r') → ψ r = ψ r' → r = r')

theorem not_src_of_img (hne : i ≠ i') {v : Fin t.shape.size} {r : List ℕ}
    (hv : vpath t v = a ++ [i] ++ r) : ¬ ∃ r, vpath t v = a ++ [i'] ++ r := by
  rintro ⟨r', hr'⟩
  rw [hv] at hr'
  simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
    List.cons.injEq] at hr'
  exact hne hr'.1

include hS2 in
theorem swapF_img (hne : i ≠ i') {v : Fin t.shape.size} {r : List ℕ}
    (hr : t.Valid (a ++ [i'] ++ r)) (hv : vpath t v = a ++ [i] ++ ψ r) :
    swapF t a i i' ψ hS1 v = vtx t (a ++ [i'] ++ r) hr := by
  have h1 := not_src_of_img hne hv
  have h2 : ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t v = a ++ [i] ++ ψ r := ⟨r, hr, hv⟩
  unfold swapF
  rw [dif_neg h1, dif_pos h2]
  apply vtx_congr
  obtain ⟨hv', he⟩ := Classical.choose_spec h2
  have he' := List.append_cancel_left (he.symm.trans hv)
  rw [hS2 _ _ hv' hr he']

theorem swapF_out {v : Fin t.shape.size} (h1 : ¬ ∃ r, vpath t v = a ++ [i'] ++ r)
    (h2 : ¬ ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t v = a ++ [i] ++ ψ r) :
    swapF t a i i' ψ hS1 v = v := by
  unfold swapF; rw [dif_neg h1, dif_neg h2]

include hS2 in
theorem swapF_invol (hne : i ≠ i') (v : Fin t.shape.size) :
    swapF t a i i' ψ hS1 (swapF t a i i' ψ hS1 v) = v := by
  by_cases h1 : ∃ r, vpath t v = a ++ [i'] ++ r
  · obtain ⟨r, hr⟩ := h1
    rw [swapF_src hS1 hr, swapF_img hS1 hS2 hne (src_valid t a i' hr) (vpath_vtx _ _ _)]
    apply vpath_inj t; rw [vpath_vtx, hr]
  · by_cases h2 : ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t v = a ++ [i] ++ ψ r
    · obtain ⟨r, hr, hv⟩ := h2
      rw [swapF_img hS1 hS2 hne hr hv, swapF_src hS1 (vpath_vtx _ _ _)]
      apply vpath_inj t; rw [vpath_vtx, hv]
    · rw [swapF_out hS1 h1 h2, swapF_out hS1 h1 h2]

end Swap

theorem snoc_cases (l : List ℕ) : l = [] ∨ ∃ l' b, l = l' ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', b, by rw [h, List.concat_eq_append]⟩

section SwapGood
variable {t : RT} {a : List ℕ} {i i' : ℕ} {ψ : List ℕ → List ℕ}
  (hS1 : ∀ r, t.Valid (a ++ [i'] ++ r) → t.Valid (a ++ [i] ++ ψ r))
  (hS2 : ∀ r r', t.Valid (a ++ [i'] ++ r) → t.Valid (a ++ [i'] ++ r') → ψ r = ψ r' → r = r')
  (hne : i ≠ i')

noncomputable def swapPerm : Equiv.Perm (Fin t.shape.size) :=
  ⟨swapF t a i i' ψ hS1, swapF t a i i' ψ hS1, swapF_invol hS1 hS2 hne, swapF_invol hS1 hS2 hne⟩

theorem swapPerm_apply (v : Fin t.shape.size) : swapPerm hS1 hS2 hne v = swapF t a i i' ψ hS1 v := rfl
theorem swapPerm_symm_apply (v : Fin t.shape.size) :
    (swapPerm hS1 hS2 hne).symm v = swapF t a i i' ψ hS1 v := rfl

variable (hS4 : ψ [] = [])
  (hS5 : ∀ r y, t.Valid (a ++ [i'] ++ (r ++ [y])) → ∃ y', ψ (r ++ [y]) = ψ r ++ [y'])
  (Bad : List ℕ → Prop)
  (hS6 : ∀ r y', t.Valid (a ++ [i'] ++ r) → t.Valid (a ++ [i] ++ (ψ r ++ [y'])) → ¬ Bad r →
      ∃ y, t.Valid (a ++ [i'] ++ (r ++ [y])) ∧ ψ (r ++ [y]) = ψ r ++ [y'])
  (hP' : t.Valid (a ++ [i']))

include hS2 hne hS4 hS5 hS6 hP' in
theorem swap_ep {x z : Fin t.shape.size} {y : ℕ} (hz : vpath t z = vpath t x ++ [y])
    (hbad : ¬ ∃ r, Bad r ∧ t.Valid (a ++ [i'] ++ r) ∧ vpath t x = a ++ [i] ++ ψ r ∧
      ¬ ∃ r2, t.Valid (a ++ [i'] ++ r2) ∧ vpath t z = a ++ [i] ++ ψ r2) :
    ∃ y', vpath t (swapF t a i i' ψ hS1 z) = vpath t (swapF t a i i' ψ hS1 x) ++ [y'] := by
  by_cases h1 : ∃ r, vpath t x = a ++ [i'] ++ r
  · obtain ⟨r, hr⟩ := h1
    have hzr : vpath t z = a ++ [i'] ++ (r ++ [y]) := by rw [hz, hr]; simp
    obtain ⟨y', hy'⟩ := hS5 r y (src_valid t a i' hzr)
    refine ⟨y', ?_⟩
    rw [swapF_src hS1 hr, swapF_src hS1 hzr, vpath_vtx, vpath_vtx, hy']; simp
  by_cases h2 : ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t x = a ++ [i] ++ ψ r
  · obtain ⟨r, hr, hx⟩ := h2
    rw [swapF_img hS1 hS2 hne hr hx, vpath_vtx]
    by_cases hz2 : ∃ r2, t.Valid (a ++ [i'] ++ r2) ∧ vpath t z = a ++ [i] ++ ψ r2
    · obtain ⟨r2, hr2, hz2⟩ := hz2
      rw [swapF_img hS1 hS2 hne hr2 hz2, vpath_vtx]
      have e1 : ψ r2 = ψ r ++ [y] := by
        have := hz2.symm.trans (hz.trans (by rw [hx]))
        simp only [List.append_assoc] at this
        exact List.append_cancel_left (List.append_cancel_left this)
      rcases snoc_cases r2 with rfl | ⟨r3, y3, rfl⟩
      · rw [hS4] at e1; simp at e1
      · obtain ⟨y4, hy4⟩ := hS5 r3 y3 hr2
        rw [hy4] at e1
        have e2 : ψ r3 = ψ r := List.append_inj_left' e1 rfl
        have hr3 : t.Valid (a ++ [i'] ++ r3) :=
          valid_of_append (q := [y3]) (by rw [List.append_assoc]; exact hr2)
        rw [hS2 _ _ hr3 hr e2]
        exact ⟨y3, by simp⟩
    · exfalso
      by_cases hb : Bad r
      · exact hbad ⟨r, hb, hr, hx, hz2⟩
      · have hzv : t.Valid (a ++ [i] ++ (ψ r ++ [y])) := by
          have := vpath_valid t z; rw [hz, hx] at this; simpa using this
        obtain ⟨y'', hv'', he''⟩ := hS6 r y hr hzv hb
        exact hz2 ⟨r ++ [y''], hv'', by rw [hz, hx, he'']; simp⟩
  rw [swapF_out hS1 h1 h2]
  by_cases hxa : vpath t x = a
  · rw [hxa] at hz
    by_cases hy : y = i'
    · subst hy
      have hz' : vpath t z = a ++ [y] ++ [] := by rw [hz]; simp
      rw [swapF_src hS1 hz', vpath_vtx, hS4, hxa]
      exact ⟨i, by simp⟩
    · by_cases hy2 : y = i
      · subst hy2
        have hz' : vpath t z = a ++ [y] ++ ψ [] := by rw [hz, hS4]; simp
        rw [swapF_img hS1 hS2 hne (by simpa using hP') hz', vpath_vtx, hxa]
        exact ⟨i', by simp⟩
      · have n1 : ¬ ∃ r, vpath t z = a ++ [i'] ++ r := by
          rintro ⟨r, hr⟩; rw [hz] at hr
          simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
            List.cons.injEq] at hr
          exact hy hr.1
        have n2 : ¬ ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t z = a ++ [i] ++ ψ r := by
          rintro ⟨r, -, hr⟩; rw [hz] at hr
          simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
            List.cons.injEq] at hr
          exact hy2 hr.1
        rw [swapF_out hS1 n1 n2, hz, hxa]; exact ⟨y, rfl⟩
  · have n1 : ¬ ∃ r, vpath t z = a ++ [i'] ++ r := by
      rintro ⟨r, hr⟩; rw [hz] at hr
      rcases snoc_cases r with rfl | ⟨r0, y0, rfl⟩
      · exact hxa (List.append_inj_left' (hr.trans (List.append_nil _)) rfl)
      · exact h1 ⟨r0, List.append_inj_left' (hr.trans (List.append_assoc _ _ _).symm) rfl⟩
    have n2 : ¬ ∃ r, t.Valid (a ++ [i'] ++ r) ∧ vpath t z = a ++ [i] ++ ψ r := by
      rintro ⟨r, hrv, hr⟩; rw [hz] at hr
      rcases snoc_cases r with rfl | ⟨r0, y0, rfl⟩
      · rw [hS4] at hr; exact hxa (List.append_inj_left' (hr.trans (List.append_nil _)) rfl)
      · obtain ⟨y1, hy1⟩ := hS5 r0 y0 hrv
        rw [hy1] at hr
        exact h2 ⟨r0, valid_of_append (q := [y0]) (by rw [List.append_assoc]; exact hrv),
          List.append_inj_left' (hr.trans (List.append_assoc _ _ _).symm) rfl⟩
    rw [swapF_out hS1 n1 n2, hz]; exact ⟨y, rfl⟩

include hS4 hS5 hS6 hP' in

theorem swap_good (u : Fin t.shape.size)
    (hu : ∀ r, Bad r → t.Valid (a ++ [i'] ++ r) → vpath t u ≠ a ++ [i'] ++ r ∧
      vpath t u ≠ a ++ [i] ++ ψ r ∧ ∀ y, vpath t u ≠ a ++ [i] ++ ψ r ++ [y]) :
    Good (treeGraph t.shape) (swapPerm hS1 hS2 hne) u := by
  intro z
  rw [swapPerm_symm_apply, swapPerm_symm_apply]
  have hinv : ∀ v, swapF t a i i' ψ hS1 (swapF t a i i' ψ hS1 v) = v := swapF_invol hS1 hS2 hne
  constructor
  · intro h
    rcases (adj_iff t _ _).1 h with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨y', hy'⟩ := swap_ep hS1 hS2 hne hS4 hS5 Bad hS6 hP' (x := swapF t a i i' ψ hS1 u) (z := swapF t a i i' ψ hS1 z) hy (by
        rintro ⟨r, hb, hr, hx, -⟩
        have := swapF_img hS1 hS2 hne hr hx
        rw [hinv] at this
        exact (hu r hb hr).1 (by rw [this, vpath_vtx]))
      rw [hinv, hinv] at hy'
      exact (adj_iff t _ _).2 (Or.inl ⟨y', hy'⟩)
    · obtain ⟨y', hy'⟩ := swap_ep hS1 hS2 hne hS4 hS5 Bad hS6 hP' (x := swapF t a i i' ψ hS1 z) (z := swapF t a i i' ψ hS1 u) hy (by
        rintro ⟨r, hb, hr, hx, hnot⟩
        have hFu : vpath t (swapF t a i i' ψ hS1 u) = a ++ [i] ++ ψ r ++ [y] := by rw [hy, hx]
        have hout := swapF_out hS1 (not_src_of_img hne (r := ψ r ++ [y]) (by rw [hFu]; simp)) hnot
        rw [hinv] at hout
        exact (hu r hb hr).2.2 y (by rw [hout, hFu]))
      rw [hinv, hinv] at hy'
      exact (adj_iff t _ _).2 (Or.inr ⟨y', hy'⟩)
  · intro h
    rcases (adj_iff t _ _).1 h with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨y', hy'⟩ := swap_ep hS1 hS2 hne hS4 hS5 Bad hS6 hP' (x := u) (z := z) hy (by
        rintro ⟨r, hb, hr, hx, -⟩
        exact (hu r hb hr).2.1 hx)
      exact (adj_iff t _ _).2 (Or.inl ⟨y', hy'⟩)
    · obtain ⟨y', hy'⟩ := swap_ep hS1 hS2 hne hS4 hS5 Bad hS6 hP' (x := z) (z := u) hy (by
        rintro ⟨r, hb, hr, hx, -⟩
        exact (hu r hb hr).2.2 y (by rw [hy, hx]))
      exact (adj_iff t _ _).2 (Or.inr ⟨y', hy'⟩)

end SwapGood

end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section PDH
variable {b : Bool} {br : ℕ} {atts' : List RT}

theorem pd_head {h y : ℕ} {q : List ℕ} :
    (pdRT b br atts' (h + 1)).Valid (y :: q) ↔ (y < br ∧ (pdRT b br atts' h).Valid q) ∨
      ∃ hy : br ≤ y ∧ y < br + atts'.length, (atts'[y - br]'(by omega)).Valid q := by
  unfold Valid
  by_cases h1 : y < br
  · rw [pd_sub_main _ h1]
    constructor
    · intro hv; exact Or.inl ⟨h1, hv⟩
    · rintro (⟨_, hv⟩ | ⟨hy, -⟩)
      · exact hv
      · omega
  · by_cases h2 : y < br + atts'.length
    · rw [pd_sub_att _ (by omega) h2]
      constructor
      · intro hv; exact Or.inr ⟨⟨by omega, h2⟩, hv⟩
      · rintro (⟨hh, -⟩ | ⟨_, hv⟩)
        · omega
        · exact hv
    · rw [pd_sub_big _ (by omega)]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or, not_and, not_exists]
      exact ⟨fun h => absurd h h1, fun hy => by omega⟩

theorem pd_zero_valid {y : ℕ} {q : List ℕ} : ¬ (pdRT b br atts' 0).Valid (y :: q) := by
  unfold Valid; rw [pd_zero_sub_cons]; simp

theorem pd_child {b1 b2 : Bool} {y : ℕ} : ∀ (r : List ℕ) (h0 h1 : ℕ), h0 ≤ h1 →
    (pdRT b1 br atts' h0).Valid r → (pdRT b2 br atts' h1).Valid (r ++ [y]) →
    (pdRT b1 br atts' h0).Valid (r ++ [y]) ∨ (MainL br r ∧ r.length = h0) := by
  intro r
  induction r with
  | nil =>
    intro h0 h1 hh _ hv
    cases h0 with
    | zero => exact Or.inr ⟨fun x hx => by simp at hx, rfl⟩
    | succ g =>
      obtain ⟨g1, rfl⟩ : ∃ g1, h1 = g1 + 1 := ⟨h1 - 1, by omega⟩
      left
      simp only [List.nil_append] at hv ⊢
      rcases pd_head.1 hv with ⟨hy, -⟩ | ⟨hy, -⟩
      · exact pd_head.2 (Or.inl ⟨hy, valid_nil _⟩)
      · exact pd_head.2 (Or.inr ⟨hy, valid_nil _⟩)
  | cons x r ih =>
    intro h0 h1 hh hs hv
    cases h0 with
    | zero => exact absurd hs pd_zero_valid
    | succ g =>
      obtain ⟨g1, rfl⟩ : ∃ g1, h1 = g1 + 1 := ⟨h1 - 1, by omega⟩
      simp only [List.cons_append] at hv ⊢
      rcases pd_head.1 hs with ⟨hx, hs'⟩ | ⟨hx, hs'⟩
      · rcases pd_head.1 hv with ⟨_, hv'⟩ | ⟨hx', -⟩
        · rcases ih g g1 (by omega) hs' hv' with h | ⟨hm, hl⟩
          · exact Or.inl (pd_head.2 (Or.inl ⟨hx, h⟩))
          · right; refine ⟨fun z hz => ?_, by simp [hl]⟩
            simp at hz; rcases hz with rfl | hz; exact hx; exact hm z hz
        · omega
      · rcases pd_head.1 hv with ⟨hx', -⟩ | ⟨_, hv'⟩
        · omega
        · exact Or.inl (pd_head.2 (Or.inr ⟨hx, hv'⟩))

end PDH

theorem mainL_cons {b x : ℕ} {q : List ℕ} : MainL b (x :: q) ↔ x < b ∧ MainL b q := by
  unfold MainL; simp

theorem mainL_append {b : ℕ} {p q : List ℕ} : MainL b (p ++ q) ↔ MainL b p ∧ MainL b q := by
  unfold MainL; simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx); exact h1 x hx; exact h2 x hx

theorem mainL_mono {b b' : ℕ} {q : List ℕ} (hb : b ≤ b') (h : MainL b q) : MainL b' q :=
  fun x hx => lt_of_lt_of_le (h x hx) hb

theorem nonmain_pos {b x : ℕ} {q0 q1 m rest : List ℕ} (h : q0 ++ x :: q1 = m ++ rest)
    (hq0 : MainL b q0) (hx : ¬ x < b) (hm : MainL b m) : m.length ≤ q0.length := by
  by_contra hlt
  push Not at hlt
  have h1 : (q0 ++ x :: q1)[q0.length]? = some x := by simp
  rw [h, List.getElem?_append_left hlt] at h1
  exact hx (hm x (List.mem_of_getElem? h1))

theorem decomp_unique {b x0 x : ℕ} {q0 q1 a r : List ℕ} (h : q0 ++ x0 :: q1 = a ++ x :: r)
    (hq0 : MainL b q0) (ha : MainL b a) (hx0 : ¬ x0 < b) (hx : ¬ x < b) :
    q0 = a ∧ x0 = x ∧ q1 = r := by
  have l1 := nonmain_pos h hq0 hx0 ha
  have l2 := nonmain_pos h.symm ha hx hq0
  obtain ⟨e1, e2⟩ := List.append_inj h (by omega)
  simp only [List.cons.injEq] at e2
  exact ⟨e1, e2.1, e2.2⟩

section Psi
variable (mm s e : ℕ)

def psiF : List ℕ → List ℕ
  | [] => []
  | y :: r => if y < mm then y :: psiF r else if y < mm + s then (y + e) :: r else (y - s) :: r

variable {mm s e}

theorem psiF_nil : psiF mm s e [] = [] := rfl

theorem psiF_main {y : ℕ} {r : List ℕ} (h : y < mm) : psiF mm s e (y :: r) = y :: psiF mm s e r := by
  simp [psiF, h]

theorem psiF_ext {y : ℕ} {r : List ℕ} (h1 : mm ≤ y) (h2 : y < mm + s) :
    psiF mm s e (y :: r) = (y + e) :: r := by
  simp [psiF, h2, show ¬ y < mm by omega]

theorem psiF_att {y : ℕ} {r : List ℕ} (h : mm + s ≤ y) : psiF mm s e (y :: r) = (y - s) :: r := by
  simp [psiF, show ¬ y < mm by omega, show ¬ y < mm + s by omega]

theorem psiF_length : ∀ r, (psiF mm s e r).length = r.length
  | [] => rfl
  | y :: r => by
    by_cases h1 : y < mm
    · rw [psiF_main h1]; simp [psiF_length r]
    · by_cases h2 : y < mm + s
      · rw [psiF_ext (by omega) h2]; simp
      · rw [psiF_att (by omega)]; simp

theorem psiF_main_app : ∀ (r0 r1 : List ℕ), MainL mm r0 → psiF mm s e (r0 ++ r1) = r0 ++ psiF mm s e r1
  | [], _, _ => rfl
  | y :: r0, r1, h => by
    rw [mainL_cons] at h
    rw [List.cons_append, psiF_main h.1, psiF_main_app r0 r1 h.2]; rfl

theorem psiF_snoc : ∀ (r : List ℕ) (y : ℕ), ∃ y', psiF mm s e (r ++ [y]) = psiF mm s e r ++ [y']
  | [], y => by
    by_cases h1 : y < mm
    · exact ⟨y, by rw [List.nil_append, psiF_main h1]; rfl⟩
    · by_cases h2 : y < mm + s
      · exact ⟨y + e, by rw [List.nil_append, psiF_ext (by omega) h2]; rfl⟩
      · exact ⟨y - s, by rw [List.nil_append, psiF_att (by omega)]; rfl⟩
  | x :: r, y => by
    by_cases h1 : x < mm
    · obtain ⟨y', hy'⟩ := psiF_snoc r y
      exact ⟨y', by rw [List.cons_append, psiF_main h1, psiF_main h1, hy']; rfl⟩
    · by_cases h2 : x < mm + s
      · exact ⟨y, by rw [List.cons_append, psiF_ext (by omega) h2, psiF_ext (by omega) h2]; rfl⟩
      · exact ⟨y, by rw [List.cons_append, psiF_att (by omega), psiF_att (by omega)]; rfl⟩

variable {A : List RT} {ℓ' : ℕ} {bt : Bool}

theorem psiF_valid (he : e = A.length) : ∀ (r : List ℕ) (h H : ℕ), h ≤ ℓ' → h ≤ H →
    (pdRT false (mm + s) A h).Valid r →
    (pdRT bt mm (A ++ List.replicate s (pdRT false (mm + s) A ℓ')) H).Valid (psiF mm s e r) := by
  intro r
  induction r with
  | nil => intro _ _ _ _ _; exact valid_nil _
  | cons y r ih =>
    intro h H h1 h2 hv
    cases h with
    | zero => exact absurd hv pd_zero_valid
    | succ h0 =>
      obtain ⟨H0, rfl⟩ : ∃ H0, H = H0 + 1 := ⟨H - 1, by omega⟩
      rcases pd_head.1 hv with ⟨hy, hv'⟩ | ⟨hy, hv'⟩
      · by_cases hm : y < mm
        · rw [psiF_main hm]
          exact pd_head.2 (Or.inl ⟨hm, ih h0 H0 (by omega) (by omega) hv'⟩)
        · rw [psiF_ext (by omega) hy]
          refine pd_head.2 (Or.inr ⟨⟨by omega, by simp; omega⟩, ?_⟩)
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_replicate]
          exact pd_valid_mono (by omega) hv'
      · rw [psiF_att (by omega)]
        refine pd_head.2 (Or.inr ⟨⟨by omega, by simp; omega⟩, ?_⟩)
        rw [List.getElem_append_left (by omega)]
        have e1 : y - s - mm = y - (mm + s) := by omega
        simp only [e1]
        exact hv'

theorem psiF_inj (he : e = A.length) : ∀ (r r' : List ℕ) (h : ℕ),
    (pdRT false (mm + s) A h).Valid r → (pdRT false (mm + s) A h).Valid r' →
    psiF mm s e r = psiF mm s e r' → r = r' := by
  intro r
  induction r with
  | nil =>
    intro r' h _ _ he'
    have := congrArg List.length he'
    rw [psiF_length, psiF_length] at this
    simp at this; exact (List.eq_nil_of_length_eq_zero this.symm).symm
  | cons y r ih =>
    intro r' h hv hv' heq
    obtain ⟨y', r'', rfl⟩ : ∃ y' r'', r' = y' :: r'' := by
      cases r' with
      | nil => have := congrArg List.length heq; rw [psiF_length, psiF_length] at this; simp at this
      | cons y' r'' => exact ⟨y', r'', rfl⟩
    cases h with
    | zero => exact absurd hv pd_zero_valid
    | succ h0 =>
      have b1 : y < mm + s + e := by
        rcases pd_head.1 hv with ⟨hy, -⟩ | ⟨hy, -⟩ <;> omega
      have b2 : y' < mm + s + e := by
        rcases pd_head.1 hv' with ⟨hy, -⟩ | ⟨hy, -⟩ <;> omega
      have tail : ∀ {z : ℕ} {q : List ℕ}, z < mm + s → (pdRT false (mm + s) A (h0 + 1)).Valid (z :: q) →
          (pdRT false (mm + s) A h0).Valid q := by
        intro z q hz hq
        rcases pd_head.1 hq with ⟨-, hq'⟩ | ⟨hz', -⟩
        · exact hq'
        · omega
      by_cases m1 : y < mm <;> by_cases m2 : y' < mm
      · rw [psiF_main m1, psiF_main m2] at heq
        simp only [List.cons.injEq] at heq
        rw [heq.1, ih r'' h0 (tail (by omega) hv) (tail (by omega) hv') heq.2]
      · exfalso
        rw [psiF_main m1] at heq
        by_cases x2 : y' < mm + s
        · rw [psiF_ext (by omega) x2] at heq; simp at heq; omega
        · rw [psiF_att (by omega)] at heq; simp at heq; omega
      · exfalso
        rw [psiF_main m2] at heq
        by_cases x1 : y < mm + s
        · rw [psiF_ext (by omega) x1] at heq; simp at heq; omega
        · rw [psiF_att (by omega)] at heq; simp at heq; omega
      · by_cases x1 : y < mm + s <;> by_cases x2 : y' < mm + s
        · rw [psiF_ext (by omega) x1, psiF_ext (by omega) x2] at heq
          simp only [List.cons.injEq] at heq
          rw [heq.2, show y = y' by omega]
        · rw [psiF_ext (by omega) x1, psiF_att (by omega)] at heq; simp at heq; omega
        · rw [psiF_att (by omega), psiF_ext (by omega) x2] at heq; simp at heq; omega
        · rw [psiF_att (by omega), psiF_att (by omega)] at heq
          simp only [List.cons.injEq] at heq
          rw [heq.2, show y = y' by omega]

theorem psiF_child (he : e = A.length) : ∀ (r : List ℕ) (h H y' : ℕ), h ≤ ℓ' → h ≤ H →
    (pdRT false (mm + s) A h).Valid r →
    (pdRT bt mm (A ++ List.replicate s (pdRT false (mm + s) A ℓ')) H).Valid (psiF mm s e r ++ [y']) →
    (∃ y, (pdRT false (mm + s) A h).Valid (r ++ [y]) ∧ psiF mm s e (r ++ [y]) = psiF mm s e r ++ [y']) ∨
      (MainL (mm + s) r ∧ r.length = h) := by
  intro r
  induction r with
  | nil =>
    intro h H y' h1 h2 _ hv
    cases h with
    | zero => exact Or.inr ⟨fun x hx => by simp at hx, rfl⟩
    | succ h0 =>
      obtain ⟨H0, rfl⟩ : ∃ H0, H = H0 + 1 := ⟨H - 1, by omega⟩
      left
      simp only [psiF_nil, List.nil_append] at hv ⊢
      have hb : y' < mm + (A.length + s) := by
        rcases pd_head.1 hv with ⟨hy, -⟩ | ⟨hy, -⟩
        · omega
        · simp at hy; omega
      by_cases c1 : y' < mm
      · exact ⟨y', pd_head.2 (Or.inl ⟨by omega, valid_nil _⟩), by rw [psiF_main c1]; rfl⟩
      · by_cases c2 : y' < mm + e
        · refine ⟨y' + s, pd_head.2 (Or.inr ⟨⟨by omega, by omega⟩, valid_nil _⟩), ?_⟩
          rw [psiF_att (by omega)]; simp
        · refine ⟨y' - e, pd_head.2 (Or.inl ⟨by omega, valid_nil _⟩), ?_⟩
          rw [psiF_ext (by omega) (by omega)]; simp; omega
  | cons x r ih =>
    intro h H y' h1 h2 hs hv
    cases h with
    | zero => exact absurd hs pd_zero_valid
    | succ h0 =>
      obtain ⟨H0, rfl⟩ : ∃ H0, H = H0 + 1 := ⟨H - 1, by omega⟩
      have bx : x < mm + s + e := by
        rcases pd_head.1 hs with ⟨hy, -⟩ | ⟨hy, -⟩ <;> omega
      by_cases c1 : x < mm
      · rw [psiF_main c1, List.cons_append] at hv
        rcases pd_head.1 hv with ⟨_, hv'⟩ | ⟨hx', -⟩
        · have hs' : (pdRT false (mm + s) A h0).Valid r := by
            rcases pd_head.1 hs with ⟨-, h'⟩ | ⟨hx', -⟩
            · exact h'
            · omega
          rcases ih h0 H0 y' (by omega) (by omega) hs' hv' with ⟨y, hy1, hy2⟩ | ⟨hm, hl⟩
          · refine Or.inl ⟨y, ?_, ?_⟩
            · rw [List.cons_append]; exact pd_head.2 (Or.inl ⟨by omega, hy1⟩)
            · rw [List.cons_append, psiF_main c1, psiF_main c1, hy2]; rfl
          · right; exact ⟨mainL_cons.2 ⟨by omega, hm⟩, by simp [hl]⟩
        · omega
      · by_cases c2 : x < mm + s
        · rw [psiF_ext (by omega) c2, List.cons_append] at hv
          have hs' : (pdRT false (mm + s) A h0).Valid r := by
            rcases pd_head.1 hs with ⟨-, h'⟩ | ⟨hx', -⟩
            · exact h'
            · omega
          rcases pd_head.1 hv with ⟨hx', -⟩ | ⟨hx', hv'⟩
          · omega
          · rw [List.getElem_append_right (by omega)] at hv'
            simp only [List.getElem_replicate] at hv'
            rcases pd_child (y := y') r h0 ℓ' (by omega) hs' hv' with h' | ⟨hm, hl⟩
            · refine Or.inl ⟨y', ?_, ?_⟩
              · rw [List.cons_append]; exact pd_head.2 (Or.inl ⟨c2, h'⟩)
              · rw [List.cons_append, psiF_ext (by omega) c2, psiF_ext (by omega) c2]; rfl
            · right; exact ⟨mainL_cons.2 ⟨c2, hm⟩, by simp [hl]⟩
        · rw [psiF_att (by omega), List.cons_append] at hv
          rcases pd_head.1 hv with ⟨hx', -⟩ | ⟨hx', hv'⟩
          · omega
          · rw [List.getElem_append_left (by omega)] at hv'
            have e1 : x - s - mm = x - (mm + s) := by omega
            simp only [e1] at hv'
            refine Or.inl ⟨y', ?_, ?_⟩
            · rw [List.cons_append]; exact pd_head.2 (Or.inr ⟨⟨by omega, by omega⟩, hv'⟩)
            · rw [List.cons_append, psiF_att (by omega), psiF_att (by omega)]; rfl

theorem psiF_skel : ∀ (r : List ℕ), MainL (mm + s) r → (MainL mm r ∧ psiF mm s e r = r) ∨
    ∃ r0 y r1, r = r0 ++ y :: r1 ∧ MainL mm r0 ∧ mm ≤ y ∧ y < mm + s ∧ MainL (mm + s) r1 ∧
      psiF mm s e r = r0 ++ (y + e) :: r1
  | [], _ => Or.inl ⟨fun x hx => by simp at hx, rfl⟩
  | y :: r, h => by
    rw [mainL_cons] at h
    by_cases c1 : y < mm
    · rcases psiF_skel r h.2 with ⟨hm, he⟩ | ⟨r0, z, r1, rfl, h0, hz1, hz2, h1, he⟩
      · exact Or.inl ⟨mainL_cons.2 ⟨c1, hm⟩, by rw [psiF_main c1, he]⟩
      · exact Or.inr ⟨y :: r0, z, r1, rfl, mainL_cons.2 ⟨c1, h0⟩, hz1, hz2, h1,
          by rw [List.cons_append, psiF_main c1, he]⟩
    · exact Or.inr ⟨[], y, r, rfl, fun x hx => by simp at hx, by omega, h.1, h.2,
        by rw [List.nil_append, psiF_ext (by omega) h.1]⟩

theorem psiF_skel_inv (he : e = A.length) : ∀ (r : List ℕ) (h : ℕ),
    (pdRT false (mm + s) A h).Valid r →
    (MainL mm (psiF mm s e r) ∨ ∃ r0 x r1, psiF mm s e r = r0 ++ x :: r1 ∧ MainL mm r0 ∧
      mm + e ≤ x ∧ x < mm + e + s ∧ MainL (mm + s) r1) → MainL (mm + s) r := by
  intro r
  induction r with
  | nil => intro _ _ _; exact fun x hx => by simp at hx
  | cons y r ih =>
    intro h hv hsk
    cases h with
    | zero => exact absurd hv pd_zero_valid
    | succ h0 =>
      have bx : y < mm + s + e := by
        rcases pd_head.1 hv with ⟨hy, -⟩ | ⟨hy, -⟩ <;> omega
      by_cases c1 : y < mm
      · have hv' : (pdRT false (mm + s) A h0).Valid r := by
          rcases pd_head.1 hv with ⟨-, h'⟩ | ⟨hx', -⟩
          · exact h'
          · omega
        rw [psiF_main c1] at hsk
        refine mainL_cons.2 ⟨by omega, ih h0 hv' ?_⟩
        rcases hsk with hm | ⟨r0, x, r1, he', h0', hx1, hx2, h1⟩
        · exact Or.inl (mainL_cons.1 hm).2
        · cases r0 with
          | nil => simp at he' <;> omega
          | cons z r0 =>
            simp only [List.cons_append, List.cons.injEq] at he'
            exact Or.inr ⟨r0, x, r1, he'.2, (mainL_cons.1 h0').2, hx1, hx2, h1⟩
      · by_cases c2 : y < mm + s
        · rw [psiF_ext (by omega) c2] at hsk
          rcases hsk with hm | ⟨r0, x, r1, he', h0', hx1, hx2, h1⟩
          · have := (mainL_cons.1 hm).1; omega
          · cases r0 with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at he'
              rw [he'.2]; exact mainL_cons.2 ⟨c2, h1⟩
            | cons z r0 =>
              simp only [List.cons_append, List.cons.injEq] at he'
              have := (mainL_cons.1 h0').1; omega
        · rw [psiF_att (by omega)] at hsk
          rcases hsk with hm | ⟨r0, x, r1, he', h0', hx1, hx2, h1⟩
          · have := (mainL_cons.1 hm).1; omega
          · cases r0 with
            | nil => simp only [List.nil_append, List.cons.injEq] at he' <;> omega
            | cons z r0 =>
              simp only [List.cons_append, List.cons.injEq] at he'
              have := (mainL_cons.1 h0').1; omega

theorem psiF_surj {r'' : List ℕ}
    (h : MainL mm r'' ∨ ∃ r0 x r1, r'' = r0 ++ x :: r1 ∧ MainL mm r0 ∧
      mm + e ≤ x ∧ x < mm + e + s ∧ MainL (mm + s) r1) :
    ∃ r, MainL (mm + s) r ∧ r.length = r''.length ∧ psiF mm s e r = r'' := by
  rcases h with hm | ⟨r0, x, r1, rfl, h0, hx1, hx2, h1⟩
  · exact ⟨r'', mainL_mono (by omega) hm, rfl, by
      have := psiF_main_app (s := s) (e := e) r'' [] hm; simpa [psiF_nil] using this⟩
  · refine ⟨r0 ++ (x - e) :: r1, mainL_append.2 ⟨mainL_mono (by omega) h0,
      mainL_cons.2 ⟨by omega, h1⟩⟩, by simp, ?_⟩
    rw [psiF_main_app _ _ h0, psiF_ext (by omega) (by omega)]
    congr 2; omega

end Psi
end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section KeyS
variable {n : ℕ}

theorem sub_valid_iff {P : List ℕ} {X : RT} (h : (top n).sub P = some X) (q : List ℕ) :
    (top n).Valid (P ++ q) ↔ X.Valid q := by
  unfold Valid; rw [sub_append, h]; rfl

theorem ssU_eq (hs : Nat.sqrt n * Nat.sqrt n = n) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) :
    ssU n (k - 1) = pdRT false (mm n k + Nat.sqrt n) (atts n (k - 1)) (depth n (k - 1)) := by
  unfold ssU; rw [mm_pred hs k hk2 hkK]

theorem atts_split (hs : Nat.sqrt n * Nat.sqrt n = n) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) :
    atts n k = atts n (k - 1) ++ List.replicate (Nat.sqrt n)
      (pdRT false (mm n k + Nat.sqrt n) (atts n (k - 1)) (depth n (k - 1))) := by
  have e := atts_succ (n := n) (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, unmark_ssRT] at e
  rw [e, ssU_eq hs hk2 hkK]

theorem attsA_len {k : ℕ} (hk2 : 2 ≤ k) : (atts n (k - 1)).length = (k - 2) * Nat.sqrt n := by
  rw [atts_length]; congr 1

theorem isDec_iff {k x : ℕ} (hk2 : 2 ≤ k) : IsDecI n k x ↔
    mm n k + (k - 2) * Nat.sqrt n ≤ x ∧ x < mm n k + (k - 2) * Nat.sqrt n + Nat.sqrt n := by
  unfold IsDecI
  have : (k - 1) * Nat.sqrt n = (k - 2) * Nat.sqrt n + Nat.sqrt n := by
    rw [← Nat.succ_mul]; congr 1; omega
  rw [this]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem not_main_of_dec {k x : ℕ} (h : IsDecI n k x) : ¬ x < mm n k := by
  unfold IsDecI at h; omega

theorem skel_src_inv {k : ℕ} {a r : List ℕ} {i' : ℕ} (hsk : SkelRel n k (a ++ i' :: r))
    (ha : MainL (mm n k) a) (hi' : IsDecI n k i') :
    MainL (mm n (k - 1)) r ∧ r.length ≤ depth n (k - 1) := by
  rcases hsk with ⟨hm, -⟩ | ⟨q0, x, q1, he, h0, -, hx, h1, hl1⟩
  · exact absurd (hm i' (by simp)) (not_main_of_dec hi')
  · obtain ⟨-, -, rfl⟩ := decomp_unique he.symm h0 ha (not_main_of_dec hx) (not_main_of_dec hi')
    exact ⟨h1, hl1⟩

theorem skel_img_inv {k : ℕ} (hk2 : 2 ≤ k) {a r : List ℕ} {i : ℕ} (hsk : SkelRel n k (a ++ i :: r))
    (ha : MainL (mm n k) a) (hi : i < mm n k) :
    MainL (mm n k) r ∨ ∃ r0 x r1, r = r0 ++ x :: r1 ∧ MainL (mm n k) r0 ∧
      mm n k + (k - 2) * Nat.sqrt n ≤ x ∧ x < mm n k + (k - 2) * Nat.sqrt n + Nat.sqrt n ∧
      MainL (mm n (k - 1)) r1 := by
  rcases hsk with ⟨hm, -⟩ | ⟨q0, x, q1, he, h0, -, hx, h1, -⟩
  · left; exact (mainL_cons.1 (mainL_append.1 hm).2).2
  · right
    have hm : MainL (mm n k) (a ++ [i]) := mainL_append.2 ⟨ha, mainL_cons.2 ⟨hi, fun _ h => by simp at h⟩⟩
    have hlen := nonmain_pos (b := mm n k) (q1 := q1) (rest := r) (by rw [← he]; simp) h0 (not_main_of_dec hx) hm
    have hpre : a ++ [i] <+: q0 := by
      apply List.prefix_of_prefix_length_le (l₃ := q0 ++ x :: q1)
      · rw [← he]; exact ⟨r, by simp⟩
      · exact List.prefix_append _ _
      · exact hlen
    obtain ⟨r0, rfl⟩ := hpre
    have e2 : r = r0 ++ x :: q1 := by
      have := he
      simp only [List.append_assoc, List.singleton_append, List.cons_append] at this
      simpa using this
    exact ⟨r0, x, q1, e2, (mainL_append.1 h0).2, ((isDec_iff hk2).1 hx).1, ((isDec_iff hk2).1 hx).2, h1⟩

theorem skel_prefix {k : ℕ} {q : List ℕ} (h : SkelRel n k q) (m : ℕ) : SkelRel n k (q.take m) := by
  rcases h with ⟨hm, hl⟩ | ⟨q0, x, q1, rfl, h0, hl0, hx, h1, hl1⟩
  · exact Or.inl ⟨fun y hy => hm y (List.mem_of_mem_take hy), by simp; omega⟩
  · by_cases hmq : m ≤ q0.length
    · left
      rw [List.take_append_of_le_length hmq]
      exact ⟨fun y hy => h0 y (List.mem_of_mem_take hy), by simp; omega⟩
    · right
      obtain ⟨m', rfl⟩ : ∃ m', m = q0.length + 1 + m' := ⟨m - q0.length - 1, by omega⟩
      refine ⟨q0, x, q1.take m', ?_, h0, hl0, hx, fun y hy => h1 y (List.mem_of_mem_take hy),
        by simp; omega⟩
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp [show q0.length + 1 + m' - q0.length = m' + 1 by omega]

theorem swap_inst (hP : Params n) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ}
    {b : Bool} (hb : (top n).sub p0 = some (pdRT b (mm n k) (atts n k) (depth n k)))
    {a : List ℕ} {T : ℕ} (ha : MainL (mm n k) a) (hal : a.length = T) (hT : T < Lk n k)
    {i i' : ℕ} (hi : i < mm n k) (hi' : IsDecI n k i') :
    ∃ φ : Equiv.Perm (Fin (top n).shape.size), (∀ v, φ (φ v) = v) ∧
      φ (root0 (top n)) = root0 (top n) ∧
      (∀ v, (¬ ∃ r, vpath (top n) v = p0 ++ a ++ [i'] ++ r) →
        (¬ ∃ r, (top n).Valid (p0 ++ a ++ [i'] ++ r) ∧
          vpath (top n) v = p0 ++ a ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r) →
        φ v = v) ∧
      (∀ v r, vpath (top n) v = p0 ++ a ++ [i'] ++ r →
        vpath (top n) (φ v) = p0 ++ a ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r) ∧
      (∀ v r, (top n).Valid (p0 ++ a ++ [i'] ++ r) →
        vpath (top n) v = p0 ++ a ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r →
        vpath (top n) (φ v) = p0 ++ a ++ [i'] ++ r) ∧
      (∀ r, (top n).Valid (p0 ++ a ++ [i'] ++ r) ↔
          (pdRT false (mm n k + Nat.sqrt n) (atts n (k - 1)) (depth n (k - 1))).Valid r) ∧
      (∀ u, ¬ Good (treeGraph (top n).shape) φ u → ∃ r, MainL (mm n k + Nat.sqrt n) r ∧
        r.length = depth n (k - 1) ∧
        (vpath (top n) u = p0 ++ a ++ [i'] ++ r ∨
          vpath (top n) u = p0 ++ a ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r ∨
          ∃ y, vpath (top n) u =
            p0 ++ a ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r ++ [y])) := by
  have hstep := hP.step k hk2 hkK
  have hTl : T + 1 + depth n (k - 1) ≤ depth n k := by unfold Lk at hT; omega
  have hmi : MainL (mm n k) (a ++ [i]) :=
    mainL_append.2 ⟨ha, mainL_cons.2 ⟨hi, fun _ h => by simp at h⟩⟩
  have hsubc : (top n).sub (p0 ++ a ++ [i]) =
      some (pdRT b (mm n k) (atts n k) (depth n k - (a ++ [i]).length)) := by
    rw [List.append_assoc, copy_sub_append hb, pd_sub_mainpath _ hmi (by simp; omega)]
  have hsubc' : (top n).sub (p0 ++ a ++ [i']) =
      some (pdRT false (mm n k + Nat.sqrt n) (atts n (k - 1)) (depth n (k - 1))) := by
    rw [List.append_assoc, copy_dec hP.sq hk2 hkK hb ha (by omega) hi', ssU_eq hP.sq hk2 hkK]
  have hatt := atts_split hP.sq hk2 hkK
  have hAl : (k - 2) * Nat.sqrt n = (atts n (k - 1)).length := (attsA_len hk2).symm
  have hH : depth n (k - 1) ≤ depth n k - (a ++ [i]).length := by simp; omega
  have hS1 : ∀ r, (top n).Valid (p0 ++ a ++ [i'] ++ r) →
      (top n).Valid (p0 ++ a ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r) := by
    intro r hr
    rw [sub_valid_iff hsubc'] at hr; rw [sub_valid_iff hsubc, hatt]
    exact psiF_valid hAl r _ _ le_rfl hH hr
  have hS2 : ∀ r r', (top n).Valid (p0 ++ a ++ [i'] ++ r) → (top n).Valid (p0 ++ a ++ [i'] ++ r') →
      psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r =
        psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r' → r = r' :=
    fun r r' hr hr' heq => psiF_inj hAl r r' _ ((sub_valid_iff hsubc' r).1 hr)
      ((sub_valid_iff hsubc' r').1 hr') heq
  have hne : i ≠ i' := fun h => not_main_of_dec hi' (h ▸ hi)
  have hS5 : ∀ r y, (top n).Valid (p0 ++ a ++ [i'] ++ (r ++ [y])) →
      ∃ y', psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) (r ++ [y]) =
        psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r ++ [y'] := fun r y _ => psiF_snoc r y
  let Bad : List ℕ → Prop := fun r => MainL (mm n k + Nat.sqrt n) r ∧ r.length = depth n (k - 1)
  have hS6 : ∀ r y', (top n).Valid (p0 ++ a ++ [i'] ++ r) →
      (top n).Valid (p0 ++ a ++ [i] ++
        (psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r ++ [y'])) → ¬ Bad r →
      ∃ y, (top n).Valid (p0 ++ a ++ [i'] ++ (r ++ [y])) ∧
        psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) (r ++ [y]) =
          psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r ++ [y'] := by
    intro r y' hr hv hbad
    rw [sub_valid_iff hsubc'] at hr; rw [sub_valid_iff hsubc, hatt] at hv
    rcases psiF_child hAl r _ _ y' le_rfl hH hr hv with ⟨y, hy1, hy2⟩ | hb'
    · exact ⟨y, by rw [sub_valid_iff hsubc']; exact hy1, hy2⟩
    · exact absurd hb' hbad
  have hP' : (top n).Valid (p0 ++ a ++ [i']) := by unfold Valid; rw [hsubc']; rfl
  refine ⟨swapPerm hS1 hS2 hne, swapF_invol hS1 hS2 hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [swapPerm_apply]
    apply swapF_out
    · rintro ⟨r, hr⟩; rw [vpath_root0] at hr; simp at hr
    · rintro ⟨r, -, hr⟩; rw [vpath_root0] at hr; simp at hr
  · intro v h1 h2; rw [swapPerm_apply]; exact swapF_out hS1 h1 h2
  · intro v r hv; rw [swapPerm_apply, swapF_src hS1 hv, vpath_vtx]
  · intro v r hr hv; rw [swapPerm_apply, swapF_img hS1 hS2 hne hr hv, vpath_vtx]
  · intro r; exact sub_valid_iff hsubc' r
  · intro u hu
    by_contra hno
    apply hu
    apply swap_good hS1 hS2 hne psiF_nil hS5 Bad hS6 hP' u
    intro r hbad _
    exact ⟨fun h => hno ⟨r, hbad.1, hbad.2, Or.inl h⟩, fun h => hno ⟨r, hbad.1, hbad.2, Or.inr (Or.inl h)⟩,
      fun y h => hno ⟨r, hbad.1, hbad.2, Or.inr (Or.inr ⟨y, h⟩)⟩⟩

end KeyS

section KeyC
variable {n : ℕ}

theorem kvalid_take (v : Fin (top n).shape.size) (m : ℕ) : (top n).Valid ((vpath (top n) v).take m) :=
  valid_of_append (q := (vpath (top n) v).drop m) (by rw [List.take_append_drop]; exact vpath_valid _ v)

noncomputable def trunc (m : ℕ) (v : Fin (top n).shape.size) : Fin (top n).shape.size :=
  vtx (top n) ((vpath (top n) v).take m) (kvalid_take v m)

theorem vpath_trunc (m : ℕ) (v : Fin (top n).shape.size) :
    vpath (top n) (trunc m v) = (vpath (top n) v).take m := vpath_vtx _ _ _

open Classical in
noncomputable def vtxD (p : List ℕ) : Fin (top n).shape.size :=
  if h : (top n).Valid p then vtx (top n) p h else root0 (top n)

theorem vpath_vtxD {p : List ℕ} (h : (top n).Valid p) : vpath (top n) (vtxD (n := n) p) = p := by
  unfold vtxD; rw [dif_pos h, vpath_vtx]

open Classical in
noncomputable def CsT (n k : ℕ) (p0 : List ℕ) (T : ℕ) : Finset (Fin (top n).shape.size) :=
  Finset.univ.filter fun c => ∃ a i, vpath (top n) c = p0 ++ a ++ [i] ∧ MainL (mm n k) a ∧
    a.length = T ∧ (i < mm n k ∨ IsDecI n k i)

def isMainT (n k : ℕ) (p0 : List ℕ) (c : Fin (top n).shape.size) : Prop :=
  ∃ a i, vpath (top n) c = p0 ++ a ++ [i] ∧ i < mm n k

theorem snoc_unique {p0 a a' : List ℕ} {i i' : ℕ} (h : p0 ++ a ++ [i] = p0 ++ a' ++ [i']) :
    a = a' ∧ i = i' := by
  have h1 := List.append_inj_left' h rfl
  have h2 := List.append_inj_right' h rfl
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨List.append_cancel_left h1, h2⟩

theorem isMainT_iff {k : ℕ} {p0 a : List ℕ} {i : ℕ} {c : Fin (top n).shape.size}
    (hc : vpath (top n) c = p0 ++ a ++ [i]) : isMainT n k p0 c ↔ i < mm n k := by
  constructor
  · rintro ⟨a', i', h', hi'⟩
    rw [hc] at h'; rw [(snoc_unique h').2]; exact hi'
  · intro hi; exact ⟨a, i, hc, hi⟩

theorem valid_child {k : ℕ} {p0 : List ℕ} {b : Bool}
    (hb : (top n).sub p0 = some (pdRT b (mm n k) (atts n k) (depth n k)))
    {a : List ℕ} (ha : MainL (mm n k) a) (hal : a.length < depth n k) {j : ℕ}
    (hj : j < mm n k + (atts n k).length) : (top n).Valid (p0 ++ a ++ [j]) := by
  unfold Valid
  rw [List.append_assoc, copy_sub_append hb, pd_sub_append_main a [j] ha hal.le]
  obtain ⟨h', hh'⟩ : ∃ h', depth n k - a.length = h' + 1 := ⟨depth n k - a.length - 1, by omega⟩
  rw [hh']
  have := pd_head (b := b) (br := mm n k) (atts' := atts n k) (h := h') (y := j) (q := [])
  unfold Valid at this
  apply this.2
  by_cases hjm : j < mm n k
  · exact Or.inl ⟨hjm, by rw [sub_nil]; rfl⟩
  · exact Or.inr ⟨⟨by omega, hj⟩, by rw [sub_nil]; rfl⟩

theorem levT_struct {k : ℕ} {p0 : List ℕ} {T : ℕ} {v : Fin (top n).shape.size}
    (hv : LevS n k p0 T v) :
    ∃ a i r, vpath (top n) v = p0 ++ a ++ [i] ++ r ∧ MainL (mm n k) a ∧ a.length = T ∧
      (i < mm n k ∨ IsDecI n k i) ∧ (Leaf1S n k p0 v ↔ ¬ i < mm n k) := by
  obtain ⟨q, hq, hsk, hlen⟩ := hv
  have hTq : T < q.length := by omega
  refine ⟨q.take T, q[T], q.drop (T + 1), ?_, ?_⟩
  · rw [hq]; simp only [List.append_assoc, List.singleton_append]
    congr 1
    rw [← List.drop_eq_getElem_cons hTq, List.take_append_drop]
  rcases hsk with ⟨hm, hl⟩ | ⟨q0, x, q1, rfl, h0, hl0, hx, h1, hl1⟩
  · refine ⟨fun y hy => hm y (List.mem_of_mem_take hy), by simp; omega,
      Or.inl (hm _ (List.getElem_mem _)), ?_⟩
    simp only [hm _ (List.getElem_mem _), not_true_eq_false, iff_false]
    rintro ⟨q0', x', q1', hq', -, -, hx', -, -⟩
    rw [hq] at hq'
    exact not_main_of_dec hx' (hm x' (by rw [List.append_cancel_left hq']; simp))
  · have hq0 : T ≤ q0.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hq0 with hlt | heq
    · have hget : (q0 ++ x :: q1)[T] = q0[T] := List.getElem_append_left hlt
      have hmT : (q0 ++ x :: q1)[T] < mm n k := by rw [hget]; exact h0 _ (List.getElem_mem _)
      refine ⟨fun y hy => ?_, by simp; omega, Or.inl hmT, ?_⟩
      · rw [List.take_append_of_le_length hlt.le] at hy; exact h0 y (List.mem_of_mem_take hy)
      · simp only [hmT, not_true_eq_false, iff_false]
        rintro ⟨q0', x', q1', hq', h0', -, hx', -, hl1'⟩
        rw [hq] at hq'
        obtain ⟨rfl, -, rfl⟩ := decomp_unique (List.append_cancel_left hq') h0 h0'
          (not_main_of_dec hx) (not_main_of_dec hx')
        simp at hlen; omega
    · subst heq
      have hget : (q0 ++ x :: q1)[q0.length] = x := by simp
      refine ⟨fun y hy => ?_, by simp, Or.inr (by rw [hget]; exact hx), ?_⟩
      · rw [List.take_append_of_le_length le_rfl, List.take_length] at hy; exact h0 y hy
      · rw [hget]
        simp only [not_main_of_dec hx, not_false_eq_true, iff_true]
        exact ⟨q0, x, q1, hq, h0, hl0, hx, h1, by simp at hlen; omega⟩

theorem skel_img (hs : Nat.sqrt n * Nat.sqrt n = n) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n)
    {a r : List ℕ} {i : ℕ} (ha : MainL (mm n k) a) (hi : i < mm n k)
    (hr : MainL (mm n k + Nat.sqrt n) r) (hlen : a.length + 1 + r.length ≤ depth n k)
    (hrl : r.length ≤ depth n (k - 1)) :
    SkelRel n k (a ++ i :: psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r) := by
  rcases psiF_skel (e := (k - 2) * Nat.sqrt n) r hr with ⟨hm, he⟩ |
      ⟨r0, y, r1, rfl, h0, hy1, hy2, h1, he⟩
  · rw [he]
    exact Or.inl ⟨mainL_append.2 ⟨ha, mainL_cons.2 ⟨hi, hm⟩⟩, by simp; omega⟩
  · rw [he]
    refine Or.inr ⟨a ++ i :: r0, y + (k - 2) * Nat.sqrt n, r1, by simp,
      mainL_append.2 ⟨ha, mainL_cons.2 ⟨hi, h0⟩⟩, by simp at hlen ⊢; omega,
      (isDec_iff hk2).2 ⟨by omega, by omega⟩, by rw [mm_pred hs k hk2 hkK]; exact h1,
      by simp at hrl; omega⟩

theorem skel_src {k : ℕ} {a r : List ℕ} {i' : ℕ} (ha : MainL (mm n k) a) (hal : a.length < depth n k)
    (hi' : IsDecI n k i') (hr : MainL (mm n (k - 1)) r) (hrl : r.length ≤ depth n (k - 1)) :
    SkelRel n k (a ++ i' :: r) :=
  Or.inr ⟨a, i', r, rfl, ha, hal, hi', hr, hrl⟩

theorem trunc_cs {p0 : List ℕ} {T : ℕ} {c : Fin (top n).shape.size} {a : List ℕ} {i : ℕ}
    (hc : vpath (top n) c = p0 ++ a ++ [i]) (hal : a.length = T) :
    vpath (top n) (trunc (p0.length + T) c) = p0 ++ a := by
  rw [vpath_trunc, hc, List.append_assoc, List.take_append, List.take_of_length_le (by simp)]
  simp [hal]

open Classical in
theorem key_P3 {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) (hs : Nat.sqrt n * Nat.sqrt n = n)
    {p0 : List ℕ} {b : Bool}
    (hb : (top n).sub p0 = some (pdRT b (mm n k) (atts n k) (depth n k))) {T : ℕ}
    (hT : T < depth n k) (c : Fin (top n).shape.size) (hc : c ∈ CsT n k p0 T) :
    ((CsT n k p0 T).filter fun c' => trunc (p0.length + T) c' = trunc (p0.length + T) c ∧
        isMainT n k p0 c').card = mm n k ∧
    ((CsT n k p0 T).filter fun c' => trunc (p0.length + T) c' = trunc (p0.length + T) c ∧
        ¬ isMainT n k p0 c').card = Nat.sqrt n := by
  simp only [CsT, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨a, i, hca, ha, hal, -⟩ := hc
  have htc := trunc_cs hca hal
  have hlen : (atts n k).length = (k - 2) * Nat.sqrt n + Nat.sqrt n := by
    rw [atts_length, ← Nat.succ_mul]; congr 1; omega
  have htr : ∀ c', (∃ a' i', vpath (top n) c' = p0 ++ a' ++ [i'] ∧ MainL (mm n k) a' ∧
      a'.length = T ∧ (i' < mm n k ∨ IsDecI n k i')) →
      (trunc (p0.length + T) c' = trunc (p0.length + T) c ↔
        ∃ i', vpath (top n) c' = p0 ++ a ++ [i'] ∧ (i' < mm n k ∨ IsDecI n k i')) := by
    rintro c' ⟨a', i', hc', ha', hal', hd⟩
    rw [← vpath_inj_iff (top n), trunc_cs hc' hal', htc]
    constructor
    · intro h; rw [List.append_cancel_left h] at hc'; exact ⟨i', hc', hd⟩
    · rintro ⟨i'', h'', -⟩
      rw [hc'] at h''; rw [(snoc_unique h'').1]
  have hval : ∀ j, j < mm n k + (atts n k).length → (top n).Valid (p0 ++ a ++ [j]) :=
    fun j hj => valid_child hb ha (by omega) hj
  have hinj : ∀ f : ℕ → ℕ, (∀ j j', f j = f j' → j = j') → ∀ (S : Finset ℕ),
      (∀ j ∈ S, f j < mm n k + (atts n k).length) →
      Set.InjOn (fun j => vtxD (n := n) (p0 ++ a ++ [f j])) S := by
    intro f hf S hS j hj j' hj' he
    have := congrArg (vpath (top n)) he
    simp only at this
    rw [vpath_vtxD (hval _ (hS j hj)), vpath_vtxD (hval _ (hS j' hj'))] at this
    exact hf _ _ (snoc_unique this).2
  constructor
  · have e : ((CsT n k p0 T).filter fun c' => trunc (p0.length + T) c' = trunc (p0.length + T) c ∧
        isMainT n k p0 c') = (Finset.range (mm n k)).image (fun j => vtxD (n := n) (p0 ++ a ++ [j])) := by
      ext c'
      simp only [CsT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hcs, ht, hm⟩
        obtain ⟨i', hc', -⟩ := (htr c' hcs).1 ht
        have hi' := (isMainT_iff hc').1 hm
        refine ⟨i', hi', vpath_inj (top n) ?_⟩
        rw [vpath_vtxD (hval _ (by omega)), hc']
      · rintro ⟨j, hj, rfl⟩
        have hv := vpath_vtxD (hval j (by omega))
        have hcs : ∃ a' i', vpath (top n) (vtxD (n := n) (p0 ++ a ++ [j])) = p0 ++ a' ++ [i'] ∧
            MainL (mm n k) a' ∧ a'.length = T ∧ (i' < mm n k ∨ IsDecI n k i') :=
          ⟨a, j, hv, ha, hal, Or.inl hj⟩
        exact ⟨hcs, (htr _ hcs).2 ⟨j, hv, Or.inl hj⟩, (isMainT_iff hv).2 hj⟩
    rw [e, Finset.card_image_of_injOn, Finset.card_range]
    exact hinj id (fun _ _ h => h) _ (fun j hj => by simp at hj; simp; omega)
  · have e : ((CsT n k p0 T).filter fun c' => trunc (p0.length + T) c' = trunc (p0.length + T) c ∧
        ¬ isMainT n k p0 c') = (Finset.range (Nat.sqrt n)).image
          (fun j => vtxD (n := n) (p0 ++ a ++ [mm n k + (k - 2) * Nat.sqrt n + j])) := by
      ext c'
      simp only [CsT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hcs, ht, hm⟩
        obtain ⟨i', hc', hd⟩ := (htr c' hcs).1 ht
        have hi' : ¬ i' < mm n k := fun h => hm ((isMainT_iff hc').2 h)
        have hd' : IsDecI n k i' := hd.resolve_left hi'
        have hb' := (isDec_iff hk2).1 hd'
        refine ⟨i' - (mm n k + (k - 2) * Nat.sqrt n), by omega, vpath_inj (top n) ?_⟩
        rw [vpath_vtxD (hval _ (by omega)), hc']
        congr 2; omega
      · rintro ⟨j, hj, rfl⟩
        have hv := vpath_vtxD (hval (mm n k + (k - 2) * Nat.sqrt n + j) (by omega))
        have hd : IsDecI n k (mm n k + (k - 2) * Nat.sqrt n + j) := (isDec_iff hk2).2 ⟨by omega, by omega⟩
        have hcs : ∃ a' i', vpath (top n) (vtxD (n := n) (p0 ++ a ++ [mm n k + (k - 2) * Nat.sqrt n + j])) =
            p0 ++ a' ++ [i'] ∧ MainL (mm n k) a' ∧ a'.length = T ∧ (i' < mm n k ∨ IsDecI n k i') :=
          ⟨a, _, hv, ha, hal, Or.inr hd⟩
        exact ⟨hcs, (htr _ hcs).2 ⟨_, hv, Or.inr hd⟩, fun h => not_main_of_dec hd ((isMainT_iff hv).1 h)⟩
    rw [e, Finset.card_image_of_injOn, Finset.card_range]
    exact hinj (fun j => mm n k + (k - 2) * Nat.sqrt n + j)
      (fun _ _ h => by simp at h; exact h) _ (fun j hj => by simp at hj; omega)

theorem pd_main_valid {br : ℕ} {atts' : List RT} {h : ℕ} {r : List ℕ} (hm : MainL br r)
    (hl : r.length ≤ h) : (pdRT false br atts' h).Valid r := by
  unfold Valid; rw [pd_sub_mainpath r hm hl]; rfl

theorem take_snoc_path {p0 a r : List ℕ} {x T : ℕ} (hal : a.length = T) :
    (p0 ++ a ++ [x] ++ r).take (p0.length + T + 1) = p0 ++ a ++ [x] :=
  List.take_left' (by simp [hal]; omega)

theorem key_P4 (hP : Params n) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ} {b : Bool}
    (hb : (top n).sub p0 = some (pdRT b (mm n k) (atts n k) (depth n k)))
    (E : Equiv.Perm (Fin (top n).shape.size) → Prop) (hE : InvD n p0 E) {T : ℕ} (hT : T < Lk n k)
    (c : Fin (top n).shape.size) (hc : c ∈ CsT n k p0 T) (c' : Fin (top n).shape.size)
    (hc' : c' ∈ CsT n k p0 T) (hpar : trunc (p0.length + T) c' = trunc (p0.length + T) c)
    (hm : isMainT n k p0 c) (hm' : ¬ isMainT n k p0 c') :
    ∃ φ : Equiv.Perm (Fin (top n).shape.size), (∀ v, φ (φ v) = v) ∧
      φ (root0 (top n)) = root0 (top n) ∧ (∀ π, E π → E (π * φ)) ∧
      (∀ u, ¬ Good (treeGraph (top n).shape) φ u →
        ∃ w, LevS n k p0 T w ∧ (w = u ∨ ∃ x, vpath (top n) u = vpath (top n) w ++ [x])) ∧
      (∀ s ≤ T, ∀ w, LevS n k p0 s w → LevS n k p0 s (φ w)) ∧
      (∀ s < T, ∀ w, LevS n k p0 s w → Leaf1S n k p0 w → Leaf1S n k p0 (φ w)) ∧
      (∀ w, LevS n k p0 T w → trunc (p0.length + T + 1) w = c →
        trunc (p0.length + T + 1) (φ w) = c') ∧
      (∀ w, LevS n k p0 T w → trunc (p0.length + T + 1) w = c' →
        trunc (p0.length + T + 1) (φ w) = c) := by
  simp only [CsT, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
  obtain ⟨a, i, hca, ha, hal, -⟩ := hc
  obtain ⟨a2, i2, hca2, -, hal2, hd2⟩ := hc'
  have hi : i < mm n k := (isMainT_iff hca).1 hm
  have hi2 : ¬ i2 < mm n k := fun h => hm' ((isMainT_iff hca2).2 h)
  have hd2' : IsDecI n k i2 := hd2.resolve_left hi2
  have e1 : a2 = a := by
    have := congrArg (vpath (top n)) hpar
    rw [trunc_cs hca2 hal2, trunc_cs hca hal] at this
    exact List.append_cancel_left this
  subst e1
  have hstep := hP.step k hk2 hkK
  have hTl : T + 1 + depth n (k - 1) ≤ depth n k := by unfold Lk at hT; omega
  have hmp := mm_pred hP.sq k hk2 hkK
  have hAl : (k - 2) * Nat.sqrt n = (atts n (k - 1)).length := (attsA_len hk2).symm
  obtain ⟨φ, hinv, hroot, hfix, hsrc, himg, hvalid, hgood⟩ := swap_inst hP hk2 hkK hb ha hal hT hi hd2'
  have Lsrc : ∀ s0 v r, vpath (top n) v = p0 ++ a2 ++ [i2] ++ r → MainL (mm n k + Nat.sqrt n) r →
      r.length + T = depth n (k - 1) + s0 → s0 ≤ T → LevS n k p0 s0 v := by
    intro s0 v r h hr hl hs0
    exact ⟨a2 ++ i2 :: r, by rw [h]; simp, skel_src ha (by omega) hd2' (by rw [hmp]; exact hr)
      (by omega), by simp; omega⟩
  have Limg : ∀ s0 v r, vpath (top n) v = p0 ++ a2 ++ [i] ++
      psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r → MainL (mm n k + Nat.sqrt n) r →
      r.length + T = depth n (k - 1) + s0 → s0 ≤ T → LevS n k p0 s0 v := by
    intro s0 v r h hr hl hs0
    exact ⟨a2 ++ i :: psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r, by rw [h]; simp,
      skel_img hP.sq hk2 hkK ha hi hr (by omega) (by omega), by simp [psiF_length]; omega⟩
  refine ⟨φ, hinv, hroot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ
    apply hE φ _ π hπ
    intro v hv
    apply hfix v
    · rintro ⟨r, hr⟩; apply hv
      refine ⟨⟨a2 ++ [i2] ++ r, by rw [hr]; simp⟩, ?_⟩
      rw [hr]; intro h; have := congrArg List.length h; simp at this
    · rintro ⟨r, -, hr⟩; apply hv
      refine ⟨⟨a2 ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r, by rw [hr]; simp⟩, ?_⟩
      rw [hr]; intro h; have := congrArg List.length h; simp at this
  · intro u hu
    obtain ⟨r, hr, hrl, h | h | ⟨y, h⟩⟩ := hgood u hu
    · exact ⟨u, Lsrc T u r h hr (by omega) le_rfl, Or.inl rfl⟩
    · exact ⟨u, Limg T u r h hr (by omega) le_rfl, Or.inl rfl⟩
    · have hv : (top n).Valid (p0 ++ a2 ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r) :=
        valid_of_append (q := [y]) (h ▸ vpath_valid _ u)
      exact ⟨_, Limg T _ r (vpath_vtx _ _ hv) hr (by omega) le_rfl, Or.inr ⟨y, by rw [h, vpath_vtx]⟩⟩
  · intro s0 hs0 w hw
    by_cases hS : ∃ r, vpath (top n) w = p0 ++ a2 ++ [i2] ++ r
    · obtain ⟨r, hr⟩ := hS
      obtain ⟨q, hq, hsk, hql⟩ := hw
      have : q = a2 ++ i2 :: r := List.append_cancel_left (hq.symm.trans (by rw [hr]; simp))
      subst this
      obtain ⟨hm1, hl1⟩ := skel_src_inv hsk ha hd2'
      exact Limg s0 (φ w) r (hsrc w r hr) (by rw [← hmp]; exact hm1) (by simp at hql; omega) hs0
    · by_cases hI : ∃ r, (top n).Valid (p0 ++ a2 ++ [i2] ++ r) ∧
          vpath (top n) w = p0 ++ a2 ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r
      · obtain ⟨r, hrv, hr⟩ := hI
        obtain ⟨q, hq, hsk, hql⟩ := hw
        have : q = a2 ++ i :: psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r :=
          List.append_cancel_left (hq.symm.trans (by rw [hr]; simp))
        subst this
        have hsk' := skel_img_inv hk2 hsk ha hi
        rw [hmp] at hsk'
        have hmr := psiF_skel_inv hAl r _ ((hvalid r).1 hrv) hsk'
        have hl := psiF_length (mm := mm n k) (s := Nat.sqrt n) (e := (k - 2) * Nat.sqrt n) r
        exact Lsrc s0 (φ w) r (himg w r hrv hr) hmr (by simp at hql; omega) hs0
      · rw [hfix w hS hI]; exact hw
  · intro s0 hs0 w hw hl
    by_cases hS : ∃ r, vpath (top n) w = p0 ++ a2 ++ [i2] ++ r
    · exfalso
      obtain ⟨r, hr⟩ := hS
      obtain ⟨q0, x, q1, hq, h0, -, hx, -, hl1⟩ := hl
      obtain ⟨q, hq', hsk, hql⟩ := hw
      have e2 : q0 ++ x :: q1 = a2 ++ i2 :: r := List.append_cancel_left (hq.symm.trans (by rw [hr]; simp))
      obtain ⟨-, -, rfl⟩ := decomp_unique e2 h0 ha (not_main_of_dec hx) (not_main_of_dec hd2')
      have e3 : q = a2 ++ i2 :: q1 := List.append_cancel_left (hq'.symm.trans (by rw [hr]; simp))
      subst e3; simp at hql; omega
    · by_cases hI : ∃ r, (top n).Valid (p0 ++ a2 ++ [i2] ++ r) ∧
          vpath (top n) w = p0 ++ a2 ++ [i] ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r
      · exfalso
        obtain ⟨r, -, hr⟩ := hI
        obtain ⟨q0, x, q1, hq, h0, -, hx, -, hl1⟩ := hl
        obtain ⟨q, hq', hsk, hql⟩ := hw
        have e2 : q0 ++ x :: q1 = (a2 ++ [i]) ++ psiF (mm n k) (Nat.sqrt n) ((k - 2) * Nat.sqrt n) r :=
          List.append_cancel_left (hq.symm.trans (by rw [hr]; simp))
        have hpos := nonmain_pos e2 h0 (not_main_of_dec hx)
          (mainL_append.2 ⟨ha, mainL_cons.2 ⟨hi, fun _ h => by simp at h⟩⟩)
        have e3 : q = q0 ++ x :: q1 := List.append_cancel_left (hq'.symm.trans hq)
        subst e3; simp at hql hpos; omega
      · rw [hfix w hS hI]; exact hl
  · intro w hw hcl
    have hpw : (vpath (top n) w).take (p0.length + T + 1) = p0 ++ a2 ++ [i] := by
      rw [← vpath_trunc, hcl, hca]
    set r'' := (vpath (top n) w).drop (p0.length + T + 1)
    have hwp : vpath (top n) w = p0 ++ a2 ++ [i] ++ r'' := by
      rw [← hpw, List.take_append_drop]
    obtain ⟨q, hq, hsk, hql⟩ := hw
    have : q = a2 ++ i :: r'' := List.append_cancel_left (hq.symm.trans (by rw [hwp]; simp))
    subst this
    have hsk' := skel_img_inv hk2 hsk ha hi
    rw [hmp] at hsk'
    obtain ⟨r, hrm, hrl, hre⟩ := psiF_surj (e := (k - 2) * Nat.sqrt n) hsk'
    have hrv : (top n).Valid (p0 ++ a2 ++ [i2] ++ r) :=
      (hvalid r).2 (pd_main_valid hrm (by simp at hql; omega))
    have := himg w r hrv (by rw [hre]; exact hwp)
    apply vpath_inj (top n)
    rw [vpath_trunc, this, take_snoc_path hal, hca2]
  · intro w hw hcl
    have hpw : (vpath (top n) w).take (p0.length + T + 1) = p0 ++ a2 ++ [i2] := by
      rw [← vpath_trunc, hcl, hca2]
    have hwp : vpath (top n) w = p0 ++ a2 ++ [i2] ++ (vpath (top n) w).drop (p0.length + T + 1) := by
      conv_lhs => rw [← List.take_append_drop (p0.length + T + 1) (vpath (top n) w)]
      rw [hpw]
    have := hsrc w _ hwp
    apply vpath_inj (top n)
    rw [vpath_trunc, this, take_snoc_path hal, hca]

open Classical in
theorem key_hyp_proof (hP : Params n)
    (tr : Fin (top n).shape.size → ProbeTree (Fin (top n).shape.size × ℕ) (Fin (top n).shape.size) Bool)
    (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ} (hC : CopyAt n k p0)
    (E : Equiv.Perm (Fin (top n).shape.size) → Prop) (hE : InvD n p0 E) :
    ∀ T < Lk n k, ∀ σ : ℕ → Bool,
      ((Finset.univ.filter fun π => E π ∧ Pat (top n) tr (LevS n k p0) (Leaf1S n k p0) T σ π ∧
        Xex (top n) tr (LevS n k p0) T π ∧ ¬ XLeaf (top n) tr (LevS n k p0) (Leaf1S n k p0) T π).card : ℝ) ≤
      rhoK n k * (Finset.univ.filter fun π => E π ∧
        Pat (top n) tr (LevS n k p0) (Leaf1S n k p0) T σ π ∧ Xex (top n) tr (LevS n k p0) T π).card := by
  intro T hT σ
  obtain ⟨b, hb⟩ := hC
  have hstep := hP.step k hk2 hkK
  have hTl : T < depth n k := by unfold Lk at hT; omega
  have hmk := mm_pos hP.sq hP.two_le k hkK
  have hsd : 1 ≤ Nat.sqrt n := by have := hP.two_le; omega
  have hneL : ∀ s v, LevS n k p0 s v → v ≠ root0 (top n) := by
    rintro s v ⟨q, hq, -, hl⟩ h
    rw [h, vpath_root0] at hq
    have := congrArg List.length hq; simp at this; omega
  have hpreL : ∀ s T' v, s < T' → LevS n k p0 T' v →
      ∃ w, LevS n k p0 s w ∧ vpath (top n) w <+: vpath (top n) v ∧ w ≠ v := by
    rintro s T' v hsT ⟨q, hq, hsk, hl⟩
    have hv : (top n).Valid (p0 ++ q.take (depth n (k - 1) + s + 1)) :=
      valid_of_append (q := q.drop (depth n (k - 1) + s + 1))
        (by rw [List.append_assoc, List.take_append_drop, ← hq]; exact vpath_valid _ v)
    refine ⟨vtx (top n) _ hv, ⟨_, vpath_vtx _ _ _, skel_prefix hsk _, by simp; omega⟩,
      ⟨q.drop (depth n (k - 1) + s + 1), by rw [vpath_vtx, hq, List.append_assoc, List.take_append_drop]⟩, ?_⟩
    intro h
    have := congrArg (fun x => (vpath (top n) x).length) h
    simp only [vpath_vtx, hq, List.length_append, List.length_take] at this
    omega
  have P1 : ∀ v, LevS n k p0 T v → trunc (p0.length + T + 1) v ∈ CsT n k p0 T := by
    intro v hv
    obtain ⟨a, i, r, hp, ha, hal, hd, -⟩ := levT_struct hv
    simp only [CsT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, i, by rw [vpath_trunc, hp, take_snoc_path hal], ha, hal, hd⟩
  have P2 : ∀ v, LevS n k p0 T v →
      (Leaf1S n k p0 v ↔ ¬ isMainT n k p0 (trunc (p0.length + T + 1) v)) := by
    intro v hv
    obtain ⟨a, i, r, hp, ha, hal, hd, hleaf⟩ := levT_struct hv
    rw [hleaf, isMainT_iff (by rw [vpath_trunc, hp, take_snoc_path hal])]
  have hkc := key_count (top n) tr (LevS n k p0) (Leaf1S n k p0) hL hneL hpreL E T σ
    (trunc (p0.length + T + 1)) (trunc (p0.length + T)) (CsT n k p0 T) (isMainT n k p0)
    (mm n k) (Nat.sqrt n) hmk hsd P1 P2 (fun c hc => key_P3 hk2 hkK hP.sq hb hTl c hc)
    (fun c hc c' hc' hp hm hm' => key_P4 hP hk2 hkK hb E hE hT c hc c' hc' hp hm hm')
  unfold rhoK
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hkc

end KeyC

end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT

section Concrete
variable (n : ℕ)

variable (tr : Fin (top n).shape.size → ProbeTree (Fin (top n).shape.size × ℕ) (Fin (top n).shape.size) Bool)

noncomputable def nD (p0 : List ℕ) (π : Equiv.Perm (Fin (top n).shape.size)) (j : ℕ) : ℕ := by
  classical
  exact ((Finset.range (j + 1)).filter fun i => ∃ u,
    AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π i u ∧ p0 <+: vpath (top n) u).card

def ExitD (k : ℕ) (p0 : List ℕ) (Q : ℕ) (π : Equiv.Perm (Fin (top n).shape.size)) : Prop :=
  ∃ j v, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v ∧ Leaf0S n k p0 v ∧
    nD n tr p0 π j < Q

def EntD (p0 : List ℕ) (π : Equiv.Perm (Fin (top n).shape.size)) : Prop :=
  ∃ v, vpath (top n) v = p0 ∧
    (v = root0 (top n) ∨ ∃ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v)

def EntFew (k : ℕ) (p0 : List ℕ) (d : Fin (top n).shape.size)
    (π : Equiv.Perm (Fin (top n).shape.size)) : Prop :=
  ∃ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j d ∧
    (∀ i < j, ¬ AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i d) ∧ nD n tr p0 π j < Qb n k

variable {n}

theorem valid_prefix {v : Fin (top n).shape.size} {p : List ℕ} (h : p <+: vpath (top n) v) :
    (top n).Valid p := by
  obtain ⟨r, hr⟩ := h
  exact valid_of_append (q := r) (by rw [hr]; exact vpath_valid _ v)

theorem ne_root_of_path {v : Fin (top n).shape.size} {i : ℕ} {p : List ℕ}
    (h : vpath (top n) v = i :: p) : v ≠ root0 (top n) := by
  intro hv; rw [hv, vpath_root0] at h; simp at h

theorem ne_root_of_ne_nil {v : Fin (top n).shape.size} (h : vpath (top n) v ≠ []) :
    v ≠ root0 (top n) := by
  intro hv; rw [hv, vpath_root0] at h; exact h rfl

theorem exists_first_ans {π : Equiv.Perm (Fin (top n).shape.size)} {j : ℕ} {v : Fin (top n).shape.size}
    (h : AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v) :
    ∃ j0 ≤ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j0 v ∧
      ∀ i < j0, ¬ AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i v := by
  classical
  have hex : ∃ m, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π m v := ⟨j, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩

theorem depth_le_nD (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {π : Equiv.Perm (Fin (top n).shape.size)} {j : ℕ} {v : Fin (top n).shape.size}
    (hv : AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v) {p0 q : List ℕ}
    (hpq : vpath (top n) v = p0 ++ q) : q.length ≤ nD n tr p0 π j := by
  classical
  have hval : ∀ i, (top n).Valid (p0 ++ q.take (i + 1)) := fun i =>
    valid_prefix (v := v) ⟨q.drop (i + 1), by rw [hpq, List.append_assoc, List.take_append_drop]⟩
  let w : ℕ → Fin (top n).shape.size := fun i => vtx (top n) (p0 ++ q.take (i + 1)) (hval i)
  have hw : ∀ i, vpath (top n) (w i) = p0 ++ q.take (i + 1) := fun i => vpath_vtx _ _ _
  have hwne : ∀ i < q.length, w i ≠ root0 (top n) := by
    intro i hi
    apply ne_root_of_ne_nil; rw [hw]; intro h'
    have h'' := congrArg List.length h'
    rw [List.length_append, List.length_take, List.length_nil] at h''; omega
  have hans : ∀ i < q.length, ∃ m ≤ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π m (w i) := by
    intro i hi
    by_cases hlast : i + 1 = q.length
    · have : w i = v := by
        apply vpath_inj; rw [hw, hpq, hlast, List.take_length]
      exact ⟨j, le_rfl, this ▸ hv⟩
    · have hne : w i ≠ v := by
        intro h; have := congrArg List.length ((hw i).symm.trans (h ▸ hpq))
        simp at this; omega
      have hpre : vpath (top n) (w i) <+: vpath (top n) v := by
        rw [hw, hpq]; exact (List.prefix_append_right_inj p0).2 (List.take_prefix _ _)
      rcases ancestor_known (top n) tr hL π j v hv (w i) hpre hne with h | ⟨m, hm, h⟩
      · exact absurd h (hwne i hi)
      · exact ⟨m, hm.le, h⟩

  have hf : ∀ i < q.length, ∃ m ≤ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π m (w i) ∧
      (∀ i' < m, ¬ AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i' (w i)) := by
    intro i hi
    obtain ⟨m, hm, ha⟩ := hans i hi
    obtain ⟨m0, hm0, ha0, hfirst⟩ := exists_first_ans tr ha
    exact ⟨m0, hm0.trans hm, ha0, hfirst⟩
  choose! f hfj hfa hff using hf
  unfold nD
  refine le_trans (by simp : q.length ≤ (Finset.range q.length).card)
    (Finset.card_le_card_of_injOn f ?_ ?_)
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨by have := hfj i hi; omega, ?_⟩
    have hne : w i ≠ root0 (top n) := hwne i hi
    obtain ⟨u, x, hux, hu, -⟩ := first_ans_parent (top n) tr hL π (f i) (w i) (hfa i hi)
      (hff i hi) hne
    refine ⟨u, hu, ?_⟩
    have h1 : p0 ++ q.take (i + 1) = vpath (top n) u ++ [x] := (hw i).symm.trans hux
    have h2 : (p0 ++ q.take (i + 1)).length = (vpath (top n) u).length + 1 := by
      rw [h1]; simp
    have h3 : vpath (top n) u = (p0 ++ q.take (i + 1)).take ((vpath (top n) u).length) := by
      rw [h1]; simp
    rw [h3]
    simp only [List.length_append, List.length_take] at h2
    exact ⟨(q.take (i + 1)).take ((vpath (top n) u).length - p0.length), by
      rw [List.take_append]; congr 1; rw [List.take_of_length_le (by omega)]⟩
  · intro i hi i' hi' hii
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    have := ansAt_unique (top n) tr (hfa i hi) (hii ▸ hfa i' hi')
    have := congrArg List.length (congrArg (vpath (top n)) this)
    rw [hw, hw] at this
    simp at this; omega

theorem nD_mono {p0 : List ℕ} {π : Equiv.Perm (Fin (top n).shape.size)} {j j' : ℕ} (h : j ≤ j') :
    nD n tr p0 π j ≤ nD n tr p0 π j' := by
  classical
  unfold nD
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega)))

theorem nD_lt {p0 : List ℕ} {π : Equiv.Perm (Fin (top n).shape.size)} {j j' : ℕ} (h : j < j')
    (hj' : ∃ u, AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π j' u ∧ p0 <+: vpath (top n) u) :
    nD n tr p0 π j < nD n tr p0 π j' := by
  classical
  unfold nD
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _
    (Finset.range_subset_range.2 (by omega)))]
  exact ⟨j', by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hj'⟩,
    by simp only [Finset.mem_filter, Finset.mem_range]; omega⟩

theorem first_addr_below (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {π : Equiv.Perm (Fin (top n).shape.size)} {j : ℕ} {d : Fin (top n).shape.size} {p0 q : List ℕ}
    (hd : vpath (top n) d = p0 ++ q) (hq : q ≠ [])
    (ha : AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j d)
    (hf : ∀ i < j, ¬ AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i d) :
    ∃ u, AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π j u ∧ p0 <+: vpath (top n) u := by
  have hne : d ≠ root0 (top n) := by
    apply ne_root_of_ne_nil; rw [hd]; simp [hq]
  obtain ⟨u, x, hux, hu, -⟩ := first_ans_parent (top n) tr hL π j d ha hf hne
  refine ⟨u, hu, ?_⟩
  obtain ⟨q', y, rfl⟩ : ∃ q' y, q = q' ++ [y] := ⟨q.dropLast, q.getLast hq,
    (List.dropLast_append_getLast hq).symm⟩
  rw [← List.append_assoc] at hd
  have := (List.append_inj' (hd.symm.trans hux) rfl).1
  rw [← this]; exact List.prefix_append _ _

theorem ansAt_mul_gen (φ : Equiv.Perm (Fin (top n).shape.size))
    {π : Equiv.Perm (Fin (top n).shape.size)} {i : ℕ}
    (heq : (trans (treeGraph (top n).shape) (root0 (top n)) tr (π * φ))[i]? =
      (trans (treeGraph (top n).shape) (root0 (top n)) tr π)[i]?) (w : Fin (top n).shape.size) :
    (AnsAt (treeGraph (top n).shape) (root0 (top n)) tr (π * φ) i w ↔
      AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i (φ w)) ∧
    (AddrAt (treeGraph (top n).shape) (root0 (top n)) tr (π * φ) i w ↔
      AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π i (φ w)) := by
  have e1 : ∀ y, (π * φ).symm y = φ.symm (π.symm y) := by
    intro y; apply (π * φ).injective; simp [Equiv.Perm.mul_apply]
  unfold AnsAt AddrAt
  rw [heq]
  constructor <;> constructor
  · rintro ⟨e, he, hw⟩; refine ⟨e, he, ?_⟩; rw [← hw, e1, Equiv.apply_symm_apply]
  · rintro ⟨e, he, hw⟩; refine ⟨e, he, ?_⟩; rw [e1, hw, Equiv.symm_apply_apply]
  · rintro ⟨e, he, hw⟩; refine ⟨e, he, ?_⟩; rw [← hw, e1, Equiv.apply_symm_apply]
  · rintro ⟨e, he, hw⟩; refine ⟨e, he, ?_⟩; rw [e1, hw, Equiv.symm_apply_apply]

theorem prefix_agree (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {π φ : Equiv.Perm (Fin (top n).shape.size)} {d : Fin (top n).shape.size}
    (hd : d ≠ root0 (top n))
    (hφ : ∀ v, ¬ (vpath (top n) d <+: vpath (top n) v ∧ vpath (top n) v ≠ vpath (top n) d) → φ v = v)
    {j : ℕ} (hfirst : ∀ i < j, ¬ AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i d) :
    ∀ i ≤ j, (trans (treeGraph (top n).shape) (root0 (top n)) tr (π * φ))[i]? =
      (trans (treeGraph (top n).shape) (root0 (top n)) tr π)[i]? := by
  have hsupp : ∀ z, (vpath (top n) d <+: vpath (top n) z ∧ vpath (top n) z ≠ vpath (top n) d) →
      (vpath (top n) d <+: vpath (top n) (φ.symm z) ∧
        vpath (top n) (φ.symm z) ≠ vpath (top n) d) := by
    intro z hz
    by_contra hc
    have := hφ _ hc
    rw [Equiv.apply_symm_apply] at this
    rw [← this] at hc; exact hc hz
  have hfix : ∀ v, ¬ (vpath (top n) d <+: vpath (top n) v ∧ vpath (top n) v ≠ vpath (top n) d) →
      φ.symm v = v := by
    intro v hv; apply φ.injective; rw [Equiv.apply_symm_apply, hφ v hv]
  have hroot : φ (root0 (top n)) = root0 (top n) := by
    apply hφ; rintro ⟨h1, h2⟩
    rw [vpath_root0] at h1 h2
    exact h2 (List.prefix_nil.1 h1).symm
  apply fun i hi => trans_mul_getElem _ _ _ hroot π j ?_ hi
  intro i hi u hu

  have hnot : ¬ vpath (top n) d <+: vpath (top n) u := by
    intro hdu
    rcases addr_known _ _ _ hL hu with hr | ⟨i', hi', ha⟩
    · rw [hr, vpath_root0] at hdu
      exact hd ((eq_root0_iff _ d).2 (List.prefix_nil.1 hdu))
    · by_cases hud : u = d
      · subst hud; exact hfirst i' (by omega) ha
      · rcases ancestor_known (top n) tr hL π i' u ha d hdu (Ne.symm hud) with hr | ⟨i'', hi'', ha'⟩
        · exact hd hr
        · exact hfirst i'' (by omega) ha'
  have hu1 : φ.symm u = u := hfix u (fun h => hnot h.1)
  intro z
  rw [hu1]
  by_cases hz : vpath (top n) d <+: vpath (top n) z ∧ vpath (top n) z ≠ vpath (top n) d
  · have hz' := hsupp z hz
    have nadj : ∀ w, (vpath (top n) d <+: vpath (top n) w ∧ vpath (top n) w ≠ vpath (top n) d) →
        ¬ (treeGraph (top n).shape).Adj u w := by
      intro w hw hadj
      rcases (adj_iff _ u w).1 hadj with ⟨x, hx⟩ | ⟨x, hx⟩
      ·
        apply hnot
        obtain ⟨r, hr⟩ := hw.1
        rw [hx] at hr hw
        rcases List.prefix_concat_iff.1 hw.1 with h | h
        · exact absurd h.symm hw.2
        · exact h
      · apply hnot
        exact hw.1.trans ⟨[x], hx.symm⟩
    constructor
    · intro h; exact absurd h (nadj _ hz')
    · intro h; exact absurd h (nadj _ hz)
  · rw [hfix z hz]

theorem nD_eq_of {p0 : List ℕ} {π π' : Equiv.Perm (Fin (top n).shape.size)} {j : ℕ}
    (h : ∀ i ≤ j, (∃ u, AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π' i u ∧
        p0 <+: vpath (top n) u) ↔
      (∃ u, AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π i u ∧ p0 <+: vpath (top n) u)) :
    nD n tr p0 π' j = nD n tr p0 π j := by
  classical
  unfold nD
  apply le_antisymm <;> apply Finset.card_le_card <;> intro i hi <;>
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  · exact ⟨hi.1, (h i (by omega)).1 hi.2⟩
  · exact ⟨hi.1, (h i (by omega)).2 hi.2⟩

theorem addrAt_unique {π : Equiv.Perm (Fin (top n).shape.size)} {j : ℕ} {u u' : Fin (top n).shape.size}
    (h : AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π j u)
    (h' : AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π j u') : u = u' := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', rfl⟩ := h'
  rw [he] at he'; cases he'; rfl

theorem dec_disj_aux {k : ℕ} {p0 q0 q0' : List ℕ} {x x' : ℕ} (hm' : MainL (mm n k) q0')
    (hx : IsDecI n k x) (hlt : q0.length < q0'.length) (P : List ℕ)
    (h1 : p0 ++ (q0 ++ [x]) <+: P) (h2 : p0 ++ (q0' ++ [x']) <+: P) : False := by
  have h3 := List.prefix_of_prefix_length_le h1 h2 (by simp; omega)
  rw [List.prefix_append_right_inj] at h3
  rcases List.prefix_concat_iff.1 h3 with h | h
  · have := congrArg List.length h; simp at this; omega
  · have := hm' x (h.subset (by simp))
    unfold IsDecI at hx; omega

theorem nD_add {p0 a b : List ℕ} (ha : p0 <+: a) (hb : p0 <+: b)
    (hab : ∀ P, a <+: P → b <+: P → False) {π : Equiv.Perm (Fin (top n).shape.size)}
    {j j' J : ℕ} (hj : j ≤ J) (hj' : j' ≤ J) :
    nD n tr a π j + nD n tr b π j' ≤ nD n tr p0 π J := by
  classical
  refine le_trans (add_le_add (nD_mono tr hj) (nD_mono tr hj')) ?_
  unfold nD
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases hi with ⟨h1, u, hu, hp⟩ | ⟨h1, u, hu, hp⟩
    · exact ⟨h1, u, hu, ha.trans hp⟩
    · exact ⟨h1, u, hu, hb.trans hp⟩
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_range] at hi hi'
    obtain ⟨-, u, hu, hp⟩ := hi
    obtain ⟨-, u', hu', hp'⟩ := hi'
    rw [addrAt_unique tr hu hu'] at hp
    exact hab _ hp hp'

theorem exit_level (hP : Params n) (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ}
    {π : Equiv.Perm (Fin (top n).shape.size)} {j : ℕ} {v : Fin (top n).shape.size}
    (hv : AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v) (hl : Leaf0S n k p0 v) :
    ∀ T < Lk n k, ∃ i ≤ j, ∃ w, LevS n k p0 T w ∧
      AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i w := by
  obtain ⟨q, hq, hm, hlen⟩ := hl
  intro T hT
  have hstep := hP.step k hk2 hkK
  unfold Lk at hT
  set m := depth n (k - 1) + T + 1 with hmdef
  have hmq : m ≤ q.length := by omega
  have hval : (top n).Valid (p0 ++ q.take m) :=
    valid_prefix (v := v) ⟨q.drop m, by rw [hq, List.append_assoc, List.take_append_drop]⟩
  set w := vtx (top n) (p0 ++ q.take m) hval
  have hw : vpath (top n) w = p0 ++ q.take m := vpath_vtx _ _ _
  have hlev : LevS n k p0 T w := by
    refine ⟨q.take m, hw, Or.inl ⟨fun x hx => hm x (List.mem_of_mem_take hx), ?_⟩, ?_⟩
    · simp; omega
    · simp; omega
  by_cases hlast : m = q.length
  · have : w = v := by apply vpath_inj; rw [hw, hq, hlast, List.take_length]
    exact ⟨j, le_rfl, w, hlev, this ▸ hv⟩
  · have hne : w ≠ v := by
      intro h; have := congrArg (fun x => (vpath (top n) x).length) h
      simp only [hw, hq, List.length_append, List.length_take] at this; omega
    have hwne : w ≠ root0 (top n) := by
      apply ne_root_of_ne_nil; rw [hw]; intro h'
      have h'' := congrArg List.length h'
      rw [List.length_append, List.length_take, List.length_nil] at h''; omega
    rcases ancestor_known (top n) tr hL π j v hv w
      (by rw [hw, hq]; exact (List.prefix_append_right_inj p0).2 (List.take_prefix _ _)) hne
      with h | ⟨i, hi, h⟩
    · exact absurd h hwne
    · exact ⟨i, hi.le, w, hlev, h⟩

theorem leaf_dec (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} {p0 q0 q1 : List ℕ} {x : ℕ} {π : Equiv.Perm (Fin (top n).shape.size)} {j jx : ℕ}
    {v d : Fin (top n).shape.size}
    (hv : AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v)
    (hq : vpath (top n) v = p0 ++ (q0 ++ x :: q1)) (hd : vpath (top n) d = p0 ++ (q0 ++ [x]))
    (hm0 : MainL (mm n k) q0) (hl0 : q0.length < depth n k) (hx : IsDecI n k x)
    (hm1 : MainL (mm n (k - 1)) q1) (hl1 : q1.length = depth n (k - 1)) (hjx : j ≤ jx)
    (hnx : nD n tr p0 π jx < Qb n k) :
    d ∈ DecV n k p0 ∧ EntFew n tr k p0 d π ∧
      (nD n tr (vpath (top n) d) π j < Qb n (k - 1) →
        ExitD n tr (k - 1) (vpath (top n) d) (Qb n (k - 1)) π) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [DecV, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q0, x, hd, hm0, hl0, hx⟩
  · have hdne : d ≠ root0 (top n) := ne_root_of_ne_nil (by rw [hd]; simp)
    have hans : ∃ i ≤ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i d := by
      by_cases hdv : d = v
      · exact ⟨j, le_rfl, hdv ▸ hv⟩
      · rcases ancestor_known (top n) tr hL π j v hv d (by rw [hd, hq]; exact ⟨q1, by simp⟩) hdv
          with h | ⟨i, hi, h⟩
        · exact absurd h hdne
        · exact ⟨i, hi.le, h⟩
    obtain ⟨i, hi, ha⟩ := hans
    obtain ⟨j0, hj0, ha0, hf0⟩ := exists_first_ans tr ha
    exact ⟨j0, ha0, hf0, lt_of_le_of_lt (nD_mono tr (by omega)) hnx⟩
  · intro hlt
    exact ⟨j, v, hv, ⟨q1, by rw [hq, hd]; simp, hm1, hl1⟩, hlt⟩

open Classical in
theorem key_hyp (hP : Params n) (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ} (hC : CopyAt n k p0)
    (E : Equiv.Perm (Fin (top n).shape.size) → Prop) (hE : InvD n p0 E) :
    ∀ T < Lk n k, ∀ σ : ℕ → Bool,
      ((Finset.univ.filter fun π => E π ∧ Pat (top n) tr (LevS n k p0) (Leaf1S n k p0) T σ π ∧
        Xex (top n) tr (LevS n k p0) T π ∧ ¬ XLeaf (top n) tr (LevS n k p0) (Leaf1S n k p0) T π).card : ℝ) ≤
      rhoK n k * (Finset.univ.filter fun π => E π ∧
        Pat (top n) tr (LevS n k p0) (Leaf1S n k p0) T σ π ∧ Xex (top n) tr (LevS n k p0) T π).card := by
  exact key_hyp_proof hP tr hL hk2 hkK hC E hE

theorem exit_xex (hP : Params n) (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ} (hC : CopyAt n k p0) {Q : ℕ}
    {π : Equiv.Perm (Fin (top n).shape.size)} (h : ExitD n tr k p0 Q π) :
    ∀ T < Lk n k, Xex (top n) tr (LevS n k p0) T π := by
  obtain ⟨j, v, hv, ⟨q, hq, hm, hlen⟩, -⟩ := h
  intro T hT
  have hstep := hP.step k hk2 hkK
  unfold Lk at hT
  set m := depth n (k - 1) + T + 1 with hmdef
  have hmq : m ≤ q.length := by omega
  have hval : (top n).Valid (p0 ++ q.take m) :=
    valid_prefix (v := v) ⟨q.drop m, by rw [hq, List.append_assoc, List.take_append_drop]⟩
  set w := vtx (top n) (p0 ++ q.take m) hval
  have hw : vpath (top n) w = p0 ++ q.take m := vpath_vtx _ _ _
  have hlev : LevS n k p0 T w := by
    refine ⟨q.take m, hw, Or.inl ⟨fun x hx => hm x (List.mem_of_mem_take hx), ?_⟩, ?_⟩
    · simp; omega
    · simp; omega
  have hwans : ∃ i, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i w := by
    by_cases hlast : m = q.length
    · have : w = v := by apply vpath_inj; rw [hw, hq, hlast, List.take_length]
      exact ⟨j, this ▸ hv⟩
    · have hne : w ≠ v := by
        intro h; have := congrArg (fun x => (vpath (top n) x).length) h
        simp only [hw, hq, List.length_append, List.length_take] at this; omega
      have hwne : w ≠ root0 (top n) := by
        apply ne_root_of_ne_nil; rw [hw]; intro h'
        have h'' := congrArg List.length h'
        rw [List.length_append, List.length_take, List.length_nil] at h''; omega
      rcases ancestor_known (top n) tr hL π j v hv w
        (by rw [hw, hq]; exact (List.prefix_append_right_inj p0).2 (List.take_prefix _ _)) hne
        with h | ⟨i, -, h⟩
      · exact absurd h hwne
      · exact ⟨i, h⟩
  obtain ⟨i, hi⟩ := hwans
  obtain ⟨j', v', h', -⟩ := exists_firstIn (top n) tr hlev hi
  exact ⟨j', v', h'⟩

theorem xex_ent (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} {p0 : List ℕ} (hC : CopyAt n k p0) :
    ∀ T π, Xex (top n) tr (LevS n k p0) T π → EntD n tr p0 π := by
  rintro T π ⟨j, v, hv⟩
  obtain ⟨q, hq, -, hlen⟩ := hv.2.1
  have hvp : (top n).Valid p0 := valid_prefix (v := v) ⟨q, hq.symm⟩
  have hwp : vpath (top n) (vtx (top n) p0 hvp) = p0 := vpath_vtx _ _ _
  have hne : vtx (top n) p0 hvp ≠ v := by
    intro h; have := congrArg (fun x => (vpath (top n) x).length) h
    simp only [hwp, hq, List.length_append] at this; omega
  rcases ancestor_known (top n) tr hL π j v hv.1 _ (by rw [hwp, hq]; exact List.prefix_append _ _)
    hne with h | ⟨i, -, h⟩
  · exact ⟨_, hwp, Or.inl h⟩
  · exact ⟨_, hwp, Or.inr ⟨i, h⟩⟩

theorem two_leaves (hP : Params n) (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ} (hC : CopyAt n k p0)
    {π : Equiv.Perm (Fin (top n).shape.size)} (h : ExitD n tr k p0 (Qb n k) π)
    {s s' : ℕ} (hs : s < Lk n k) (hs' : s' < Lk n k)
    (hl : XLeaf (top n) tr (LevS n k p0) (Leaf1S n k p0) s π)
    (hl' : XLeaf (top n) tr (LevS n k p0) (Leaf1S n k p0) s' π) (hne : s ≠ s') :
    ∃ d ∈ DecV n k p0, EntFew n tr k p0 d π ∧ ExitD n tr (k - 1) (vpath (top n) d) (Qb n (k - 1)) π := by
  obtain ⟨jx, vx, hvx, hlx, hnx⟩ := h
  obtain ⟨j1, v1, hF1, hL1⟩ := hl
  obtain ⟨j2, v2, hF2, hL2⟩ := hl'
  have ht : ∀ {s j v}, s < Lk n k → FirstIn (top n) tr π (LevS n k p0 s) j v → j ≤ jx := by
    intro s j v hs hF
    obtain ⟨i, hi, w, hw, hwa⟩ := exit_level tr hP hL hk2 hkK hvx hlx s hs
    by_contra hc; exact hF.2.2 i (by omega) w hw hwa
  have hj1 := ht hs hF1
  have hj2 := ht hs' hF2
  obtain ⟨q0, x, q1, hq, hm0, hl0, hx, hm1, hl1⟩ := hL1
  obtain ⟨q0', x', q1', hq', hm0', hl0', hx', hm1', hl1'⟩ := hL2
  have hlen1 : q0.length = s := by
    obtain ⟨r, hr, -, hrl⟩ := hF1.2.1
    have : r = q0 ++ x :: q1 := List.append_cancel_left (hr.symm.trans hq)
    subst this; simp at hrl; omega
  have hlen2 : q0'.length = s' := by
    obtain ⟨r, hr, -, hrl⟩ := hF2.2.1
    have : r = q0' ++ x' :: q1' := List.append_cancel_left (hr.symm.trans hq')
    subst this; simp at hrl; omega
  have hv1 : (top n).Valid (p0 ++ (q0 ++ [x])) := valid_prefix (v := v1) ⟨q1, by rw [hq]; simp⟩
  have hv2 : (top n).Valid (p0 ++ (q0' ++ [x'])) := valid_prefix (v := v2) ⟨q1', by rw [hq']; simp⟩
  have hd1 : vpath (top n) (vtx (top n) _ hv1) = p0 ++ (q0 ++ [x]) := vpath_vtx _ _ _
  have hd2 : vpath (top n) (vtx (top n) _ hv2) = p0 ++ (q0' ++ [x']) := vpath_vtx _ _ _
  obtain ⟨A1, B1, C1⟩ := leaf_dec tr hL hF1.1 hq hd1 hm0 hl0 hx hm1 hl1 hj1 hnx
  obtain ⟨A2, B2, C2⟩ := leaf_dec tr hL hF2.1 hq' hd2 hm0' hl0' hx' hm1' hl1' hj2 hnx
  have hdisj : ∀ P, vpath (top n) (vtx (top n) _ hv1) <+: P →
      vpath (top n) (vtx (top n) _ hv2) <+: P → False := by
    intro P h1 h2; rw [hd1] at h1; rw [hd2] at h2
    rcases lt_or_gt_of_ne (show q0.length ≠ q0'.length by omega) with hlt | hlt
    · exact dec_disj_aux hm0' hx hlt P h1 h2
    · exact dec_disj_aux hm0 hx' hlt P h2 h1
  have hsum := nD_add tr (p0 := p0) (by rw [hd1]; exact List.prefix_append _ _)
    (by rw [hd2]; exact List.prefix_append _ _) hdisj (π := π) hj1 hj2
  have hQ : Qb n k = 2 * Qb n (k - 1) := by
    unfold Qb; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]; ring
  by_cases h1 : nD n tr (vpath (top n) (vtx (top n) _ hv1)) π j1 < Qb n (k - 1)
  · exact ⟨_, A1, B1, C1 h1⟩
  · exact ⟨_, A2, B2, C2 (by omega)⟩

theorem decV_copy (hP : Params n) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ Nat.sqrt n) {p0 : List ℕ}
    (hC : CopyAt n k p0) {d : Fin (top n).shape.size} (hd : d ∈ DecV n k p0) :
    CopyAt n (k - 1) (vpath (top n) d) := by
  simp only [DecV, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨q0, x, hq, hm, hl, hx⟩ := hd
  obtain ⟨b, hb⟩ := hC
  exact ⟨false, by rw [hq]; exact copy_dec hP.sq hk2 hkK hb hm hl hx⟩

theorem invD_entFew (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} {p0 : List ℕ} (E : Equiv.Perm (Fin (top n).shape.size) → Prop) (hE : InvD n p0 E)
    {d : Fin (top n).shape.size} (hd : d ∈ DecV n k p0) :
    InvD n (vpath (top n) d) (fun π => E π ∧ EntFew n tr k p0 d π) := by
  intro φ hφ π ⟨hEπ, j, ha, hf, hn⟩
  simp only [DecV, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨q0, x, hq, -⟩ := hd
  have hdne : d ≠ root0 (top n) := ne_root_of_ne_nil (by rw [hq]; simp)
  have hbelow : ∀ v, vpath (top n) d <+: vpath (top n) v → p0 <+: vpath (top n) v := by
    intro v hv; rw [hq] at hv; exact (List.prefix_append _ _).trans hv
  have hφ0 : ∀ v, ¬ (p0 <+: vpath (top n) v ∧ vpath (top n) v ≠ p0) → φ v = v := by
    intro v hv; apply hφ; rintro ⟨h1, h2⟩; apply hv
    refine ⟨hbelow v h1, ?_⟩
    intro he; rw [he, hq] at h1
    have := h1.length_le; simp at this
  have hmaps : ∀ u, (vpath (top n) d <+: vpath (top n) u ∧ vpath (top n) u ≠ vpath (top n) d) →
      (vpath (top n) d <+: vpath (top n) (φ u) ∧ vpath (top n) (φ u) ≠ vpath (top n) d) := by
    intro u hu; by_contra hc
    have h1 := hφ (φ u) hc
    have h2 : φ u = u := φ.injective h1
    rw [h2] at hc; exact hc hu
  have hPφ : ∀ u, p0 <+: vpath (top n) (φ u) ↔ p0 <+: vpath (top n) u := by
    intro u
    by_cases hu : vpath (top n) d <+: vpath (top n) u ∧ vpath (top n) u ≠ vpath (top n) d
    · exact ⟨fun _ => hbelow u hu.1, fun _ => hbelow _ (hmaps u hu).1⟩
    · rw [hφ u hu]
  have hagree := prefix_agree tr hL hdne hφ hf
  have hφd : φ d = d := hφ d (fun h => h.2 rfl)
  refine ⟨hE φ hφ0 π hEπ, j, ?_, ?_, ?_⟩
  · have := (ansAt_mul_gen tr φ (hagree j le_rfl) d).1
    rw [hφd] at this; exact this.2 ha
  · intro i hi h
    have := (ansAt_mul_gen tr φ (hagree i hi.le) d).1
    rw [hφd] at this; exact hf i hi (this.1 h)
  · rw [nD_eq_of tr (π := π) (fun i hi => ?_)]
    · exact hn
    constructor
    · rintro ⟨u, hu, hp⟩
      exact ⟨φ u, ((ansAt_mul_gen tr φ (hagree i hi) u).2).1 hu, (hPφ u).2 hp⟩
    · rintro ⟨u, hu, hp⟩
      refine ⟨φ.symm u, ((ansAt_mul_gen tr φ (hagree i hi) (φ.symm u)).2).2 (by simpa using hu), ?_⟩
      rw [← hPφ, Equiv.apply_symm_apply]; exact hp

open Classical in
theorem entFew_count (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} {p0 : List ℕ} (π : Equiv.Perm (Fin (top n).shape.size)) :
    ((DecV n k p0).filter fun d => EntFew n tr k p0 d π).card ≤ Qb n k := by
  set S := (DecV n k p0).filter fun d => EntFew n tr k p0 d π
  have hS : ∀ d ∈ S, ∃ j, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j d ∧
      (∀ i < j, ¬ AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π i d) ∧
      nD n tr p0 π j < Qb n k ∧
      ∃ u, AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π j u ∧ p0 <+: vpath (top n) u := by
    intro d hd
    simp only [S, Finset.mem_filter, DecV, Finset.mem_univ, true_and] at hd
    obtain ⟨⟨q0, x, hq, -⟩, j, ha, hf, hn⟩ := hd
    exact ⟨j, ha, hf, hn, first_addr_below tr hL hq (by simp) ha hf⟩
  choose! g hga hgf hgn hgu using hS
  have hpos : ∀ d ∈ S, 1 ≤ nD n tr p0 π (g d) := by
    intro d hd
    unfold nD
    apply Finset.card_pos.2
    exact ⟨g d, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hgu d hd⟩⟩
  have := Finset.card_le_card_of_injOn (s := S) (t := Finset.Ico 1 (Qb n k))
    (fun d => nD n tr p0 π (g d)) ?_ ?_
  · simp only [Nat.card_Ico] at this; omega
  · intro d hd
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact ⟨hpos d hd, hgn d hd⟩
  · intro d hd d' hd' hdd
    simp only at hdd
    have hgg : g d = g d' := by
      rcases lt_trichotomy (g d) (g d') with h | h | h
      · exact absurd hdd (Nat.ne_of_lt (nD_lt tr h (hgu d' hd')))
      · exact h
      · exact absurd hdd (Nat.ne_of_gt (nD_lt tr h (hgu d hd)))
    exact ansAt_unique (top n) tr (hga d hd) (hgg ▸ hga d' hd')

theorem entFew_ent (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {k : ℕ} {p0 : List ℕ} {d : Fin (top n).shape.size} (hd : d ∈ DecV n k p0)
    {π : Equiv.Perm (Fin (top n).shape.size)} (h : EntFew n tr k p0 d π) : EntD n tr p0 π := by
  obtain ⟨j, hj, -, -⟩ := h
  simp only [DecV, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨q0, x, hq, -⟩ := hd
  have hvp : (top n).Valid p0 := valid_prefix (v := d) ⟨q0 ++ [x], hq.symm⟩
  have hwp : vpath (top n) (vtx (top n) p0 hvp) = p0 := vpath_vtx _ _ _
  have hne : vtx (top n) p0 hvp ≠ d := by
    intro h; have := congrArg (fun x => (vpath (top n) x).length) h
    simp only [hwp, hq, List.length_append, List.length_singleton] at this; omega
  rcases ancestor_known (top n) tr hL π j d hj _ (by rw [hwp, hq]; exact List.prefix_append _ _)
    hne with h | ⟨i, -, h⟩
  · exact ⟨_, hwp, Or.inl h⟩
  · exact ⟨_, hwp, Or.inr ⟨i, h⟩⟩

theorem base_case (hP : Params n) (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr)
    {p0 : List ℕ} (hC : CopyAt n 1 p0) (π : Equiv.Perm (Fin (top n).shape.size)) :
    ¬ ExitD n tr 1 p0 (Qb n 1) π := by
  rintro ⟨j, v, hv, ⟨q, hq, -, hlen⟩, hnD⟩
  have := depth_le_nD tr hL hv hq
  have := hP.base
  omega

theorem rhoK_nonneg (k : ℕ) : 0 ≤ rhoK n k := by
  unfold rhoK; positivity

theorem rhoK_le_one (k : ℕ) : rhoK n k ≤ 1 := by
  unfold rhoK
  rcases Nat.eq_zero_or_pos (mm n k + Nat.sqrt n) with h | h
  · have : (mm n k : ℝ) + Nat.sqrt n = 0 := by exact_mod_cast h
    rw [this, div_zero]; norm_num
  · rw [div_le_one (by exact_mod_cast h)]; linarith [(Nat.cast_nonneg (Nat.sqrt n) : (0:ℝ) ≤ _)]

theorem Bb_nonneg : ∀ k, 0 ≤ Bb n k
  | 0 => le_rfl
  | 1 => le_rfl
  | k + 2 => by
    rw [Bb]
    have := Bb_nonneg (k + 1)
    have := rhoK_nonneg (n := n) (k + 2)
    positivity

open Classical in
theorem S_ind (hP : Params n) (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr) :
    ∀ k, 1 ≤ k → k ≤ Nat.sqrt n → ∀ p0, CopyAt n k p0 →
      ∀ E : Equiv.Perm (Fin (top n).shape.size) → Prop, InvD n p0 E →
      ((Finset.univ.filter fun π => E π ∧ ExitD n tr k p0 (Qb n k) π).card : ℝ) ≤
        Bb n k * (Finset.univ.filter fun π => E π ∧ EntD n tr p0 π).card := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro _ p0 hC E _
    have : (Finset.univ.filter fun π => E π ∧ ExitD n tr 1 p0 (Qb n 1) π) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      exact fun _ => base_case tr hP hL hC π
    rw [this, Finset.card_empty, Nat.cast_zero, Bb, zero_mul]
  | succ k hk ih =>
    intro hkK p0 hC E hE
    have hk2 : 2 ≤ k + 1 := by omega
    set L := Lk n (k + 1)
    have hL1 : 1 ≤ L := by
      have := hP.step (k + 1) hk2 hkK
      simp only [L, Lk]; omega
    set C := ((Finset.univ.filter fun π => E π ∧ EntD n tr p0 π).card : ℝ)

    let A1 : Equiv.Perm (Fin (top n).shape.size) → Prop := fun π => E π ∧
      (∀ T < L, Xex (top n) tr (LevS n (k + 1) p0) T π) ∧
      (∀ s s', s < L → s' < L → XLeaf (top n) tr (LevS n (k + 1) p0) (Leaf1S n (k + 1) p0) s π →
        XLeaf (top n) tr (LevS n (k + 1) p0) (Leaf1S n (k + 1) p0) s' π → s = s')
    let A2 : Fin (top n).shape.size → Equiv.Perm (Fin (top n).shape.size) → Prop := fun d π =>
      (E π ∧ EntFew n tr (k + 1) p0 d π) ∧ ExitD n tr k (vpath (top n) d) (Qb n k) π
    have hsub : (Finset.univ.filter fun π => E π ∧ ExitD n tr (k + 1) p0 (Qb n (k + 1)) π) ⊆
        (Finset.univ.filter A1) ∪ (DecV n (k + 1) p0).biUnion (fun d => Finset.univ.filter (A2 d)) := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      obtain ⟨hEπ, hX⟩ := hπ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      by_cases hone : ∀ s s', s < L → s' < L →
          XLeaf (top n) tr (LevS n (k + 1) p0) (Leaf1S n (k + 1) p0) s π →
          XLeaf (top n) tr (LevS n (k + 1) p0) (Leaf1S n (k + 1) p0) s' π → s = s'
      · left
        exact ⟨hEπ, exit_xex tr hP hL hk2 hkK hC hX, hone⟩
      · right
        push Not at hone
        obtain ⟨s, s', hs, hs', hl, hl', hne⟩ := hone
        obtain ⟨d, hd, hd1, hd2⟩ := two_leaves tr hP hL hk2 hkK hC hX hs hs' hl hl' hne
        exact ⟨d, hd, ⟨hEπ, hd1⟩, by simpa using hd2⟩
    have h1 : ((Finset.univ.filter A1).card : ℝ) ≤ (L + 1) * rhoK n (k + 1) ^ (L - 1) * C :=
      chain_bound (top n) tr (LevS n (k + 1) p0) (Leaf1S n (k + 1) p0) E (EntD n tr p0)
        (rhoK n (k + 1)) (rhoK_nonneg _) (rhoK_le_one _) L hL1 (xex_ent tr hL hC)
        (key_hyp tr hP hL hk2 hkK hC E hE)
    have h2 : ∀ d ∈ DecV n (k + 1) p0, ((Finset.univ.filter (A2 d)).card : ℝ) ≤
        Bb n k * (Finset.univ.filter fun π => E π ∧ EntFew n tr (k + 1) p0 d π).card := by
      intro d hd
      have hCd := decV_copy hP hk2 hkK hC hd
      have := ih (by omega) (vpath (top n) d) (by simpa using hCd) _ (invD_entFew tr hL E hE hd)
      refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left ?_ (Bb_nonneg k)))
      · exact_mod_cast Finset.card_le_card (fun π hπ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A2] at hπ ⊢; exact hπ)
      · exact_mod_cast Finset.card_le_card (fun π hπ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hπ.1)
    have h3 : (∑ d ∈ DecV n (k + 1) p0,
        ((Finset.univ.filter fun π => E π ∧ EntFew n tr (k + 1) p0 d π).card : ℝ)) ≤
        Qb n (k + 1) * C := by
      have e : (∑ d ∈ DecV n (k + 1) p0,
          (Finset.univ.filter fun π => E π ∧ EntFew n tr (k + 1) p0 d π).card) =
          ∑ π ∈ Finset.univ.filter (fun π => E π ∧ EntD n tr p0 π),
            ((DecV n (k + 1) p0).filter fun d => EntFew n tr (k + 1) p0 d π).card := by
        simp only [Finset.card_eq_sum_ones]
        apply Finset.sum_comm'
        · intro d π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hd, hE', hF⟩; exact ⟨⟨hd, hF⟩, hE', entFew_ent tr hL hd hF⟩
          · rintro ⟨⟨hd, hF⟩, hE', -⟩; exact ⟨hd, hE', hF⟩
      have : (∑ d ∈ DecV n (k + 1) p0,
          (Finset.univ.filter fun π => E π ∧ EntFew n tr (k + 1) p0 d π).card) ≤
          Qb n (k + 1) * (Finset.univ.filter (fun π => E π ∧ EntD n tr p0 π)).card := by
        rw [e, mul_comm]
        calc _ ≤ ∑ π ∈ Finset.univ.filter (fun π => E π ∧ EntD n tr p0 π), Qb n (k + 1) :=
              Finset.sum_le_sum (fun π _ => entFew_count tr hL π)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have h := (Nat.cast_le (α := ℝ)).2 this
      push_cast at h
      exact h
    calc ((Finset.univ.filter fun π => E π ∧ ExitD n tr (k + 1) p0 (Qb n (k + 1)) π).card : ℝ)
        ≤ ((Finset.univ.filter A1).card : ℝ) +
          ∑ d ∈ DecV n (k + 1) p0, ((Finset.univ.filter (A2 d)).card : ℝ) := by
          have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_biUnion_le _))
          exact_mod_cast this
      _ ≤ (L + 1) * rhoK n (k + 1) ^ (L - 1) * C + ∑ d ∈ DecV n (k + 1) p0,
          Bb n k * ((Finset.univ.filter fun π => E π ∧ EntFew n tr (k + 1) p0 d π).card : ℝ) :=
          add_le_add h1 (Finset.sum_le_sum h2)
      _ ≤ (L + 1) * rhoK n (k + 1) ^ (L - 1) * C + Bb n k * (Qb n (k + 1) * C) := by
          rw [← Finset.mul_sum]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (Bb_nonneg k))
      _ = Bb n (k + 1) * C := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Bb]; ring

end Concrete
end SignFreeOracle.Separation.Tree

namespace SignFreeOracle.Separation.Tree
open SignFreeOracle.Separation DynOracleConn RT QAlgorithms.Complexity

section Final
variable {n : ℕ}

theorem card_filter_mono {α : Type} [Fintype α] (P Q : α → Prop) (_ : DecidablePred P)
    (_ : DecidablePred Q) (h : ∀ a, P a → Q a) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
  Finset.card_le_card (fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact h a ha)

theorem copy_top : CopyAt n (Nat.sqrt n) [] := ⟨true, by rw [sub_nil]; rfl⟩

theorem unmark_sub_mark : ∀ (p : List ℕ) (t s : RT), t.unmark.sub p = some s → s.mark = false := by
  intro p
  induction p with
  | nil => intro t s h; obtain ⟨b, cs⟩ := t; rw [unmark_node, sub_nil] at h; cases h; rfl
  | cons i p ih =>
    intro t s h
    obtain ⟨b, cs⟩ := t
    rw [unmark_node, sub_cons] at h
    rw [List.getElem?_map] at h
    cases hc : cs[i]? with
    | none => rw [hc] at h; simp at h
    | some c => rw [hc] at h; exact ih c s h

theorem pd_marked {br : ℕ} {atts' : List RT} (hat : ∀ t ∈ atts', t.unmark = t) {h : ℕ} {p : List ℕ}
    {s : RT} (hs : (pdRT true br atts' h).sub p = some s) (hm : s.mark = true) :
    MainL br p ∧ p.length = h := by
  have hv : (pdRT true br atts' h).Valid p := by unfold Valid; rw [hs]; rfl
  rcases pd_valid_cases hv with ⟨hmain, hl⟩ | ⟨q0, i, r, rfl, hm0, hl0, hi, -⟩
  · refine ⟨hmain, ?_⟩
    rw [pd_sub_mainpath p hmain hl] at hs
    cases hs
    by_contra hne
    obtain ⟨h', hh'⟩ : ∃ h', h - p.length = h' + 1 := ⟨h - p.length - 1, by omega⟩
    rw [hh', pdRT_succ] at hm; simp [mark] at hm
  · exfalso
    rw [pd_sub_append_main q0 _ hm0 hl0.le] at hs
    obtain ⟨h', hh'⟩ : ∃ h', h - q0.length = h' + 1 := ⟨h - q0.length - 1, by omega⟩
    rw [hh', pd_sub_att _ hi.1 hi.2] at hs
    rw [← hat _ (List.getElem_mem _)] at hs
    have := unmark_sub_mark _ _ _ hs
    rw [this] at hm; exact Bool.false_ne_true hm

theorem top_eq : top n = pdRT true (mm n (Nat.sqrt n)) (atts n (Nat.sqrt n)) (depth n (Nat.sqrt n)) := rfl

theorem marked_iff_leaf0 (hP : Params n) (v : Fin (top n).shape.size) :
    v.val ∈ (top n).shape.marked ↔ Leaf0S n (Nat.sqrt n) [] v := by
  rw [marked_iff]
  constructor
  · rintro ⟨p, s, hs, hm, hv⟩
    have hs' := hs
    rw [top_eq] at hs'
    obtain ⟨hmain, hl⟩ := pd_marked (unmark_mem_atts _) hs' hm
    have hpv : (top n).Valid p := by unfold Valid; rw [hs]; rfl
    have hvv : v = vtx (top n) p hpv := Fin.ext hv
    refine ⟨p, by rw [hvv, vpath_vtx]; rfl, hmain, hl⟩
  · rintro ⟨q, hq, hmain, hl⟩
    simp only [List.nil_append] at hq
    refine ⟨vpath (top n) v, node true [], ?_, rfl, (idx_vpath _ v).symm⟩
    rw [hq, top_eq, pd_sub_mainpath q hmain hl.le, hl, Nat.sub_self, pdRT_zero]

theorem root_not_leaf0 (hP : Params n) : ¬ Leaf0S n (Nat.sqrt n) [] (root0 (top n)) := by
  rintro ⟨q, hq, -, hl⟩
  rw [vpath_root0, List.nil_append] at hq
  subst hq
  have := hP.step (Nat.sqrt n) hP.two_le le_rfl
  simp at hl; omega

theorem rhoK_le (hs : Nat.sqrt n * Nat.sqrt n = n) (h2 : 2 ≤ Nat.sqrt n) (k : ℕ) (hk : 1 ≤ k) :
    rhoK n k ≤ 1 - 1 / (2 * (Nat.sqrt n : ℝ)) := by
  have hmm : mm n k + Nat.sqrt n ≤ 2 * n := by
    unfold mm degree
    have : Nat.sqrt n ≤ k * Nat.sqrt n := Nat.le_mul_of_pos_left _ hk
    have : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  unfold rhoK
  have hspos : (0:ℝ) < Nat.sqrt n := by exact_mod_cast (by omega : 0 < Nat.sqrt n)
  have h1 : ((mm n k : ℝ) + Nat.sqrt n) ≤ 2 * n := by exact_mod_cast hmm
  have hn : (n:ℝ) = Nat.sqrt n * Nat.sqrt n := by exact_mod_cast hs.symm
  rw [div_le_iff₀ (by positivity)]
  have h3 : ((mm n k : ℝ) + Nat.sqrt n) / (2 * Nat.sqrt n) ≤ Nat.sqrt n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e : (1 - 1 / (2 * (Nat.sqrt n : ℝ))) * ((mm n k : ℝ) + Nat.sqrt n) =
      (mm n k : ℝ) + Nat.sqrt n - ((mm n k : ℝ) + Nat.sqrt n) / (2 * Nat.sqrt n) := by
    field_simp
  rw [e]; linarith

theorem Bb_le_geom (τ Q : ℝ) (hτ : 0 ≤ τ) (hQ : 1 ≤ Q) (K : ℕ)
    (ht : ∀ k, 2 ≤ k → k ≤ K → ((Lk n k : ℝ) + 1) * rhoK n k ^ (Lk n k - 1) ≤ τ)
    (hq : ∀ k, k ≤ K → (Qb n k : ℝ) ≤ Q) :
    ∀ k ≤ K, Bb n k ≤ τ * (2 * Q) ^ k := by
  intro k hk
  induction k with
  | zero => show Bb n 0 ≤ _; simp only [Bb, pow_zero, mul_one]; exact hτ
  | succ k ih =>
    cases k with
    | zero => show Bb n 1 ≤ _; simp only [Bb]; positivity
    | succ j =>
      rw [Bb]
      have h1 := ht (j + 2) (by omega) hk
      have h2 := hq (j + 2) hk
      have h3 := ih (by omega)
      have hB : 0 ≤ Bb n (j + 1) := Bb_nonneg _
      have hp : 1 ≤ (2 * Q) ^ (j + 1) := one_le_pow₀ (by linarith)
      calc _ ≤ τ + Q * (τ * (2 * Q) ^ (j + 1)) :=
            add_le_add h1 (mul_le_mul h2 h3 hB (by linarith))
        _ ≤ τ * (2 * Q) ^ (j + 1 + 1) := by
          rw [pow_succ (2 * Q) (j + 1)]
          nlinarith [mul_nonneg hτ (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le hQ hp))]

theorem numA (n s a D : ℝ) (hnpos : 0 < n) (hn64 : 64 ≤ n) (hsn : s ≤ n) (hs0 : 0 ≤ s) (ha0 : 0 ≤ a)
    (han : a ≤ n) (hDhi : D ≤ 20 * n * s * a) (hn_exp : n = Real.exp a) : D + 1 ≤ Real.exp (4 * a) := by
  have e : Real.exp (4 * a) = n ^ 4 := by
    rw [show (4:ℝ) * a = ((4:ℕ):ℝ) * a by norm_num, Real.exp_nat_mul, ← hn_exp]
  rw [e]
  have h1 : s * a ≤ n * n := mul_le_mul hsn han ha0 (by linarith)
  have h2 : 20 * n * s * a ≤ 20 * n * (n * n) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 20 * n)
    linarith [show 20 * n * s * a = 20 * n * (s * a) by ring]
  have h3 : 20 * n * (n * n) + 1 ≤ n ^ 4 := by
    have hnn : 1 ≤ n * n * n := by nlinarith
    have : n ^ 4 = n * (n * n * n) := by ring
    rw [this]; nlinarith
  linarith

theorem numB (n s a D : ℝ) (hs1 : 1 ≤ s) (hDlo : 10 * n * s * a ≤ D) :
    Real.exp (-(D - 1) / (2 * s)) ≤ Real.exp (1 - 5 * n * a) := by
  apply Real.exp_le_exp.2
  rw [div_le_iff₀ (by positivity)]
  have : (1 - 5 * n * a) * (2 * s) = 2 * s - 10 * n * s * a := by ring
  rw [this]; linarith

theorem numC (m s : ℕ) (a : ℝ) (hs : s * s = m) (hs2 : 2 ≤ s) (hn64 : 64 ≤ m) (ha1 : 1 ≤ a)
    (hn_exp : (m:ℝ) = Real.exp a) : (2 * (4 * (m:ℝ) * 2 ^ s)) ^ s ≤ Real.exp (2 * m * a) := by
  rw [show (2 * (4 * (m:ℝ) * 2 ^ s)) = 8 * m * 2 ^ s by ring, mul_pow, ← pow_mul, hs]
  have hmR : (64:ℝ) ≤ m := by exact_mod_cast hn64
  have e2 : Real.exp (2 * m * a) = Real.exp (m * a) * Real.exp (m * a) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2]
  have h2s : ((2 * s : ℕ) : ℝ) ≤ m := by
    have : 2 * s ≤ m := by rw [← hs]; exact Nat.mul_le_mul_right s hs2
    exact_mod_cast this
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · calc (8 * (m:ℝ)) ^ s ≤ ((m:ℝ) ^ 2) ^ s := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = Real.exp (((2 * s : ℕ) : ℝ) * a) := by
        rw [Real.exp_nat_mul, ← hn_exp, ← pow_mul]
      _ ≤ Real.exp (m * a) := by
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_right h2s (by linarith)
  · calc (2:ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by
          have := Real.add_one_le_exp 1; linarith) _
      _ = Real.exp (m * 1) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (m * a) := Real.exp_le_exp.2 (by
          have : (0:ℝ) ≤ m := by positivity
          nlinarith)

theorem numTau (s D : ℕ) (hs2 : (2:ℝ) ≤ s) (hD1 : 1 ≤ D) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 - 1 / (2 * (s:ℝ))) :
    ρ ^ (D - 1) ≤ Real.exp (-((D:ℝ) - 1) / (2 * s)) := by
  have hc0 : (0:ℝ) ≤ 1 - 1 / (2 * s) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  calc ρ ^ (D - 1) ≤ (1 - 1 / (2 * (s:ℝ))) ^ (D - 1) := pow_le_pow_left₀ h0 hρ _
    _ ≤ Real.exp (-(1 / (2 * (s:ℝ)))) ^ (D - 1) :=
        pow_le_pow_left₀ hc0 (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-((D:ℝ) - 1) / (2 * s)) := by
        rw [← Real.exp_nat_mul]; congr 1
        rw [Nat.cast_sub hD1]; push_cast
        have : (s:ℝ) ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
        field_simp

theorem numFinal (n a : ℝ) (hn64 : 64 ≤ n) (ha1 : 1 ≤ a) (X Y Z : ℝ) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hZ0 : 0 ≤ Z) (hX : X ≤ Real.exp (4 * a)) (hY : Y ≤ Real.exp (1 - 5 * n * a))
    (hZ : Z ≤ Real.exp (2 * n * a)) : X * Y * Z ≤ Real.exp (-2 * n * a) := by
  calc X * Y * Z ≤ Real.exp (4 * a) * Real.exp (1 - 5 * n * a) * Real.exp (2 * n * a) := by
        gcongr
    _ = Real.exp (4 * a + (1 - 5 * n * a) + 2 * n * a) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-2 * n * a) := Real.exp_le_exp.2 (by nlinarith)

theorem depth_facts (hn : 64 ≤ n) (hs : Nat.sqrt n * Nat.sqrt n = n)
    (hdep : ∀ k, 1 ≤ k → k ≤ Nat.sqrt n →
      (depth n k : ℝ) = (k : ℝ) * 10 * n * Real.sqrt n * logN n) :
    (∀ k, 1 ≤ k → k ≤ Nat.sqrt n → depth n k = k * depth n 1) ∧
    10 * (n:ℝ) * Nat.sqrt n * Real.log n ≤ depth n 1 ∧
    (depth n 1 : ℝ) ≤ 20 * (n:ℝ) * Nat.sqrt n * Real.log n ∧ 1 ≤ Real.log n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (n:ℝ) = Nat.sqrt n * Nat.sqrt n := by exact_mod_cast hs.symm
  have hsqrt : Real.sqrt n = Nat.sqrt n := by rw [hnR]; exact Real.sqrt_mul_self (by positivity)
  have hs1 : 1 ≤ Nat.sqrt n := by
    by_contra h
    have : Nat.sqrt n = 0 := by omega
    rw [this] at hs; omega
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have ha1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9
    have : (64:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlogN : logN n = Real.log n / Real.log 2 := rfl
  have hdk : ∀ k, 1 ≤ k → k ≤ Nat.sqrt n →
      (depth n k : ℝ) = k * (10 * n * Nat.sqrt n * (Real.log n / Real.log 2)) := by
    intro k h1 h2; rw [hdep k h1 h2, hsqrt, hlogN]; ring
  have hD : (depth n 1 : ℝ) = 10 * n * Nat.sqrt n * (Real.log n / Real.log 2) := by
    simpa using hdk 1 le_rfl hs1
  have hdiv1 : Real.log n ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2pos]; nlinarith
  have hdiv2 : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    rw [div_le_iff₀ hl2pos]; nlinarith
  have hnsa : 0 ≤ 10 * (n:ℝ) * Nat.sqrt n := by positivity
  refine ⟨fun k h1 h2 => ?_, ?_, ?_, ha1⟩
  · have := hdk k h1 h2
    rw [← hD] at this; exact_mod_cast this
  · rw [hD]; exact mul_le_mul_of_nonneg_left hdiv1 hnsa
  · rw [hD]
    have := mul_le_mul_of_nonneg_left hdiv2 hnsa
    linarith [show 10 * (n:ℝ) * Nat.sqrt n * (2 * Real.log n) = 20 * n * Nat.sqrt n * Real.log n by ring]

theorem Bb_bound : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    Params n ∧ Bb n (Nat.sqrt n) ≤ (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) := by
  refine ⟨64, fun n hn hA => ?_⟩
  obtain ⟨-, hs, hdep, -⟩ := hA
  obtain ⟨hDk, hDlo, hDhi, ha1⟩ := depth_facts hn hs hdep
  have hs2 : 2 ≤ Nat.sqrt n := by
    by_contra h
    have : Nat.sqrt n ≤ 1 := by omega
    have : Nat.sqrt n * Nat.sqrt n ≤ 1 := by nlinarith
    omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (n:ℝ) = Nat.sqrt n * Nat.sqrt n := by exact_mod_cast hs.symm
  have hs2R : (2:ℝ) ≤ Nat.sqrt n := by exact_mod_cast hs2
  have han : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  have hD1R : (1:ℝ) ≤ depth n 1 := by
    have : (1:ℝ) ≤ 10 * (n:ℝ) * Nat.sqrt n * Real.log n := by
      have h1 : (1:ℝ) ≤ n * Nat.sqrt n := by nlinarith
      have h2 : (1:ℝ) ≤ n * Nat.sqrt n * Real.log n := by nlinarith
      linarith
    linarith
  have hD1 : 1 ≤ depth n 1 := by exact_mod_cast hD1R
  have hLk : ∀ k, 2 ≤ k → k ≤ Nat.sqrt n → Lk n k = depth n 1 := by
    intro k h1 h2
    unfold Lk
    rw [hDk k (by omega) h2, hDk (k - 1) (by omega) (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]; omega
  have hP : Params n := by
    refine ⟨hs, hs2, ?_, ?_⟩
    · show 4 * n * 2 ^ 1 ≤ depth n 1
      have : ((4 * n * 2 ^ 1 : ℕ) : ℝ) ≤ (depth n 1 : ℝ) := by
        push_cast
        have : (8:ℝ) * n ≤ 10 * (n:ℝ) * Nat.sqrt n * Real.log n := by
          have h1 : (2:ℝ) * n ≤ n * Nat.sqrt n := by nlinarith
          have h2 : (n:ℝ) * Nat.sqrt n ≤ n * Nat.sqrt n * Real.log n := by
            have : (0:ℝ) ≤ n * Nat.sqrt n := by positivity
            nlinarith
          linarith
        linarith
      exact_mod_cast this
    · intro k h1 h2
      rw [hDk k (by omega) h2, hDk (k - 1) (by omega) (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]; omega
  refine ⟨hP, ?_⟩
  have ht : ∀ k, 2 ≤ k → k ≤ Nat.sqrt n → ((Lk n k : ℝ) + 1) * rhoK n k ^ (Lk n k - 1) ≤
      ((depth n 1 : ℝ) + 1) * Real.exp (-((depth n 1 : ℝ) - 1) / (2 * Nat.sqrt n)) := by
    intro k h1 h2
    rw [hLk k h1 h2]
    exact mul_le_mul_of_nonneg_left (numTau _ _ hs2R hD1 _ (rhoK_nonneg _)
      (rhoK_le hs hs2 k (by omega))) (by positivity)
  have hQ1 : (1:ℝ) ≤ Qb n (Nat.sqrt n) := by
    unfold Qb; push_cast
    have : (1:ℝ) ≤ 2 ^ Nat.sqrt n := one_le_pow₀ (by norm_num)
    nlinarith
  have hq : ∀ k, k ≤ Nat.sqrt n → (Qb n k : ℝ) ≤ Qb n (Nat.sqrt n) := by
    intro k hk; unfold Qb
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
  have hgeom := Bb_le_geom _ _ (by positivity) hQ1 (Nat.sqrt n) ht hq (Nat.sqrt n) le_rfl
  have hn_exp : (n:ℝ) = Real.exp (Real.log n) := (Real.exp_log hnpos).symm
  have hsn : (Nat.sqrt n : ℝ) ≤ n := by rw [hnR]; nlinarith
  have hA' := numA n (Nat.sqrt n) (Real.log n) (depth n 1) hnpos hn64 hsn (by positivity)
    (by linarith) han hDhi hn_exp
  have hB' := numB n (Nat.sqrt n) (Real.log n) (depth n 1) (by linarith) hDlo
  have hC' := numC n (Nat.sqrt n) (Real.log n) hs hs2 hn ha1 hn_exp
  have hfin := numFinal n (Real.log n) hn64 ha1 _ _ _ (by positivity) (by positivity) (by positivity)
    hA' hB' hC'
  have e : (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) = Real.exp (-2 * n * Real.log n) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    show Real.log 2 * (-2 * n * (Real.log n / Real.log 2)) = _
    have : Real.log 2 ≠ 0 := by have := Real.log_two_gt_d9; intro h; rw [h] at this; norm_num at this
    field_simp
  rw [e]
  refine hgeom.trans (le_of_eq_of_le ?_ hfin)
  unfold Qb; push_cast; ring

open Classical in
theorem det_bound (hP : Params n)
    (tr : Fin (top n).shape.size → ProbeTree (Fin (top n).shape.size × ℕ) (Fin (top n).shape.size) Bool)
    (hL : LocalAlg (treeGraph (top n).shape) (root0 (top n)) tr) (q : ℕ)
    (hq : q < Qb n (Nat.sqrt n))
    (hb : ∀ π, (trans (treeGraph (top n).shape) (root0 (top n)) tr π).length ≤ q) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (top n).shape.size) =>
      (π.symm (π (root0 (top n)))).val ∈ (top n).shape.marked ∨
      ∃ e ∈ trans (treeGraph (top n).shape) (root0 (top n)) tr π,
        (π.symm e.1.1).val ∈ (top n).shape.marked ∨ (π.symm e.2).val ∈ (top n).shape.marked).card : ℝ)
      ≤ Bb n (Nat.sqrt n) * Fintype.card (Equiv.Perm (Fin (top n).shape.size)) := by
  have hK1 : 1 ≤ Nat.sqrt n := le_trans (by norm_num) hP.two_le
  have hS := S_ind tr hP hL (Nat.sqrt n) hK1 le_rfl [] copy_top (fun _ => True)
    (fun _ _ _ _ => trivial)
  have himp : ∀ π : Equiv.Perm (Fin (top n).shape.size),
      ((π.symm (π (root0 (top n)))).val ∈ (top n).shape.marked ∨
      ∃ e ∈ trans (treeGraph (top n).shape) (root0 (top n)) tr π,
        (π.symm e.1.1).val ∈ (top n).shape.marked ∨ (π.symm e.2).val ∈ (top n).shape.marked) →
      ExitD n tr (Nat.sqrt n) [] (Qb n (Nat.sqrt n)) π := by
    intro π hπ

    have hans : ∃ j v, AnsAt (treeGraph (top n).shape) (root0 (top n)) tr π j v ∧
        Leaf0S n (Nat.sqrt n) [] v := by
      rcases hπ with h | ⟨e, he, h | h⟩
      · simp only [Equiv.symm_apply_apply] at h
        exact absurd ((marked_iff_leaf0 hP _).1 h) (root_not_leaf0 hP)
      · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 he
        have hk := addr_known _ _ _ hL (⟨e, by rw [List.getElem?_eq_getElem hi, hie], rfl⟩ :
          AddrAt (treeGraph (top n).shape) (root0 (top n)) tr π i (π.symm e.1.1))
        rcases hk with hr | ⟨i', -, ha⟩
        · rw [hr] at h; exact absurd ((marked_iff_leaf0 hP _).1 h) (root_not_leaf0 hP)
        · exact ⟨i', _, ha, (marked_iff_leaf0 hP _).1 h⟩
      · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 he
        exact ⟨i, _, ⟨e, by rw [List.getElem?_eq_getElem hi, hie], rfl⟩, (marked_iff_leaf0 hP _).1 h⟩
    obtain ⟨j, v, hj, hv⟩ := hans
    refine ⟨j, v, hj, hv, ?_⟩
    have hjlen : j < (trans (treeGraph (top n).shape) (root0 (top n)) tr π).length := by
      obtain ⟨e, he, -⟩ := hj
      exact (List.getElem?_eq_some_iff.1 he).1
    have : nD n tr [] π j ≤ j + 1 := by
      unfold nD
      exact (Finset.card_filter_le _ _).trans (by simp)
    have := hb π
    omega
  refine le_trans (Nat.cast_le.2 (card_filter_mono _ _ _ _ ?_)) (le_trans hS ?_)
  · intro π hπ
    exact ⟨trivial, himp π hπ⟩
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_univ _)) (Bb_nonneg _)

theorem main_for (hP : Params n) (T : TreeShape) (hT : T = (top n).shape) :
    ∀ (root : Fin T.size), root.val = 0 →
    ∀ (q : ℕ) (A : RandomQuery (Fin T.size × ℕ) (Fin T.size) (Fin T.size)),
      q < 4 * n * 2 ^ Nat.sqrt n → A.budget q → RootLocal (treeGraph T) A root →
      permMean (fun π => traceProbability A (anyGraphQuery (treeGraph T) π) (π root)
        (fun history => (π.symm (π root)).val ∈ T.marked ∨
          ∃ e ∈ history, (π.symm e.1.1).val ∈ T.marked ∨ (π.symm e.2).val ∈ T.marked)) ≤
        Bb n (Nat.sqrt n) := by
  subst hT
  intro root hroot q A hq hb hloc
  have hr : root = root0 (top n) := Fin.ext hroot
  subst hr
  classical
  set NP := Fintype.card (Equiv.Perm (Fin (top n).shape.size))
  have hNP : (0 : ℝ) < NP := by exact_mod_cast Fintype.card_pos
  let P : Equiv.Perm (Fin (top n).shape.size) → Bits A.coins → Prop := fun π r =>
    (π.symm (π (root0 (top n)))).val ∈ (top n).shape.marked ∨
      ∃ e ∈ (A.tree (π (root0 (top n))) r).transcript (anyGraphQuery (treeGraph (top n).shape) π),
        (π.symm e.1.1).val ∈ (top n).shape.marked ∨ (π.symm e.2).val ∈ (top n).shape.marked
  have hdet : ∀ r, ((Finset.univ.filter fun π => P π r).card : ℝ) ≤ Bb n (Nat.sqrt n) * NP := by
    intro r
    have hloc' : LocalAlg (treeGraph (top n).shape) (root0 (top n)) (fun x => A.tree x r) :=
      fun π k e he => hloc π r k e he
    exact le_trans (Nat.cast_le.2 (card_filter_mono _ _ _ _ (fun π h => h)))
      (det_bound hP (fun x => A.tree x r) hloc' q hq (fun π => hb _ r _))
  unfold permMean traceProbability
  rw [div_le_iff₀ hNP]
  have hsum : (∑ π : Equiv.Perm (Fin (top n).shape.size),
      ((Finset.univ.filter fun r => P π r).card : ℝ) / 2 ^ A.coins) =
      (∑ r : Bits A.coins, ((Finset.univ.filter fun π => P π r).card : ℝ)) / 2 ^ A.coins := by
    rw [← Finset.sum_div]
    congr 1
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have h2c : (0 : ℝ) < 2 ^ A.coins := by positivity
  calc _ ≤ (∑ π : Equiv.Perm (Fin (top n).shape.size),
      ((Finset.univ.filter fun r => P π r).card : ℝ) / 2 ^ A.coins) := by
        apply Finset.sum_le_sum; intro π _
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Nat.cast_le.2 (card_filter_mono _ _ _ _ (fun r h => h))
    _ = (∑ r : Bits A.coins, ((Finset.univ.filter fun π => P π r).card : ℝ)) / 2 ^ A.coins := hsum
    _ ≤ (∑ _r : Bits A.coins, Bb n (Nat.sqrt n) * NP) / 2 ^ A.coins := by
        gcongr with r; exact hdet r
    _ = Bb n (Nat.sqrt n) * NP := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast
        field_simp

theorem hitting_general_proof : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    let T := selfSimilar n (Nat.sqrt n)
    ∀ (root : Fin T.size), root.val = 0 →
    ∀ (q : ℕ) (A : RandomQuery (Fin T.size × ℕ) (Fin T.size) (Fin T.size)),
      q < 4 * n * 2 ^ Nat.sqrt n → A.budget q → RootLocal (treeGraph T) A root →
      permMean (fun π => traceProbability A (anyGraphQuery (treeGraph T) π) (π root)
        (fun history => (π.symm (π root)).val ∈ T.marked ∨
          ∃ e ∈ history, (π.symm e.1.1).val ∈ T.marked ∨ (π.symm e.2).val ∈ T.marked)) ≤
        (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) := by
  obtain ⟨n₀, hB⟩ := Bb_bound
  refine ⟨n₀, fun n hn hA => ?_⟩
  obtain ⟨hP, hbnd⟩ := hB n hn hA
  intro T root hroot q A hq hb hloc
  have hK1 : 1 ≤ Nat.sqrt n := le_trans (by norm_num) hP.two_le
  exact le_trans (main_for hP (selfSimilar n (Nat.sqrt n)) (selfSimilar_eq n _ hK1) root hroot
    q A hq hb hloc) hbnd

end Final
end SignFreeOracle.Separation.Tree

open SignFreeOracle.Separation QAlgorithms.Complexity in
theorem solution : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    let T := selfSimilar n (Nat.sqrt n)
    ∀ (root : Fin T.size), root.val = 0 →
    ∀ (q : ℕ) (A : RandomQuery (Fin T.size × ℕ) (Fin T.size) (Fin T.size)),
      q < 4 * n * 2 ^ Nat.sqrt n → A.budget q → RootLocal (treeGraph T) A root →
      permMean (fun π => traceProbability A (anyGraphQuery (treeGraph T) π) (π root)
        (fun history => (π.symm (π root)).val ∈ T.marked ∨
          ∃ e ∈ history, (π.symm e.1.1).val ∈ T.marked ∨ (π.symm e.2).val ∈ T.marked)) ≤
        (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) :=
  SignFreeOracle.Separation.Tree.hitting_general_proof
