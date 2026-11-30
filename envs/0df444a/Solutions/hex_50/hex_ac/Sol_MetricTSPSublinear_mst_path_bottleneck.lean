-- Prove2me | solution 1 for MetricTSPSublinear.mst_path_bottleneck
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:19.271527+00:00
-- url     : https://prove2.me/submissions/9136b562-94e3-46e9-9817-2eb71a66c455

import Mathlib

section

/-!
# The merge process of Claim 9.12 (Azarmehr–Behnezhad, arXiv:2611.04283, p.43–44)

Terminals `Fin (m+1)`, merge edges `(ea j, eb j)`, `j : Fin m`, processed in the order `j = 0, 1, …, m-1`.
Tree nodes `Fin (2m+2)`: node `0` is the root `z`, merge step `j` creates node `m - j` (so merge nodes are
`1, …, m`, numbered in reverse creation order), terminal `i` is node `m + 1 + i`.

The state after `s` steps is a pair `(rt, pa)`: `rt i` is the current root of the component of terminal `i`, and
`pa` is the parent array built so far (`0` = not yet set). Step `s` with edge `(a, b)`, `r₁ = rt a`, `r₂ = rt b`,
`w = node (m - s)`: set `pa r₁ = pa r₂ = w` and redirect every terminal whose root is `r₁` or `r₂` to `w`.
This is exactly the procedure of the paper ("create a new node r joined to the current component roots r₁, r₂").
-/

open scoped Classical

namespace MTSPGT
open SimpleGraph

section Merge
variable {m : ℕ} (ea eb : Fin m → Fin (m + 1))

/-- `ℕ`-indexed endpoint (junk `0` beyond `m`). -/
def ext (e : Fin m → Fin (m + 1)) (j : ℕ) : Fin (m + 1) := if h : j < m then e ⟨j, h⟩ else 0

lemma ext_fin (e : Fin m → Fin (m + 1)) (j : Fin m) : ext e j = e j := by
  simp [ext, j.isLt]

/-- The node of terminal `i`. -/
def tnode (i : Fin (m + 1)) : Fin (2 * m + 1 + 1) := ⟨m + 1 + i.val, by omega⟩

/-- The node created by merge step `j`. -/
def mnode (m j : ℕ) : Fin (2 * m + 1 + 1) := ⟨m - j, by omega⟩

@[simp] lemma tnode_val (i : Fin (m + 1)) : (tnode i).val = m + 1 + i.val := rfl
@[simp] lemma mnode_val (j : ℕ) : (mnode m j).val = m - j := rfl

lemma tnode_inj : Function.Injective (tnode (m := m)) := by
  intro a b h
  have := congrArg Fin.val h
  simp at this
  exact Fin.ext this

/-- The state: (current component roots, parent array). -/
abbrev State (m : ℕ) := (Fin (m + 1) → Fin (2 * m + 1 + 1)) × (Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1))

/-- One merge step. -/
def step (s : ℕ) (st : State m) : State m :=
  (fun i => if st.1 i = st.1 (ext ea s) ∨ st.1 i = st.1 (ext eb s) then mnode m s else st.1 i,
   fun x => if x = st.1 (ext ea s) ∨ x = st.1 (ext eb s) then mnode m s else st.2 x)

/-- The state after `s` steps. -/
def state : ℕ → State m
  | 0 => (tnode, fun _ => 0)
  | s + 1 => step ea eb s (state s)

/-- Component roots after `s` steps. -/
def rt (s : ℕ) : Fin (m + 1) → Fin (2 * m + 1 + 1) := (state ea eb s).1
/-- Parent array after `s` steps. -/
def pa (s : ℕ) : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1) := (state ea eb s).2

/-- The final parent array: the constructed tree. -/
def par : Fin (2 * m + 1 + 1) → Fin (2 * m + 1 + 1) := pa ea eb m

lemma rt_zero (i : Fin (m + 1)) : rt ea eb 0 i = tnode i := rfl
lemma pa_zero (x : Fin (2 * m + 1 + 1)) : pa ea eb 0 x = 0 := rfl

/-- The two roots joined at step `s`. -/
def R12 (s : ℕ) (x : Fin (2 * m + 1 + 1)) : Prop :=
  x = rt ea eb s (ext ea s) ∨ x = rt ea eb s (ext eb s)

lemma rt_succ (s : ℕ) (i : Fin (m + 1)) :
    rt ea eb (s + 1) i = if R12 ea eb s (rt ea eb s i) then mnode m s else rt ea eb s i := by
  simp only [rt, R12, state, step]; congr

lemma pa_succ (s : ℕ) (x : Fin (2 * m + 1 + 1)) :
    pa ea eb (s + 1) x = if R12 ea eb s x then mnode m s else pa ea eb s x := by
  simp only [pa, rt, R12, state, step]; congr

/-- The basic invariants. -/
theorem inv (s : ℕ) (hs : s ≤ m) :
    (∀ i, (rt ea eb s i = tnode i ∨ (rt ea eb s i).val ≤ m) ∧ m - s < (rt ea eb s i).val) ∧
    (∀ x, pa ea eb s x = 0 ∨
      (m - s < (pa ea eb s x).val ∧ (pa ea eb s x).val ≤ m ∧ (pa ea eb s x).val < x.val)) ∧
    (∀ x : Fin (2 * m + 1 + 1), x.val ≤ m - s → pa ea eb s x = 0) ∧
    (∀ i, pa ea eb s (rt ea eb s i) = 0) := by
  induction s with
  | zero =>
    refine ⟨fun i => ⟨Or.inl rfl, ?_⟩, fun x => Or.inl rfl, fun x _ => rfl, fun i => rfl⟩
    simp [rt_zero]; omega
  | succ s ih =>
    obtain ⟨hA, hB, hC, hD⟩ := ih (by omega)
    have hR : ∀ x, R12 ea eb s x → m - s < x.val := by
      rintro x (h | h) <;> rw [h] <;> exact (hA _).2
    refine ⟨fun i => ?_, fun x => ?_, fun x hx => ?_, fun i => ?_⟩
    · rw [rt_succ]
      split_ifs with h
      · refine ⟨Or.inr ?_, ?_⟩ <;> simp <;> omega
      · exact ⟨(hA i).1, by have := (hA i).2; omega⟩
    · rw [pa_succ]
      split_ifs with h
      · right; have := hR x h; simp; omega
      · rcases hB x with h' | h'
        · exact Or.inl h'
        · right; omega
    · rw [pa_succ]
      split_ifs with h
      · have := hR x h; omega
      · exact hC x (by omega)
    · rw [rt_succ]
      split_ifs with h
      · rw [pa_succ, if_neg]
        · exact hC _ (by simp)
        · intro h'; have := hR _ h'; simp at this
      · rw [pa_succ, if_neg h]; exact hD i

lemma rt_gt (s : ℕ) (hs : s ≤ m) (i : Fin (m + 1)) : m - s < (rt ea eb s i).val :=
  ((inv ea eb s hs).1 i).2

lemma rt_ne_zero (s : ℕ) (hs : s ≤ m) (i : Fin (m + 1)) : rt ea eb s i ≠ 0 := by
  intro h; have := rt_gt ea eb s hs i; rw [h] at this; simp at this

lemma pa_zero_zero (s : ℕ) (hs : s ≤ m) : pa ea eb s 0 = 0 :=
  (inv ea eb s hs).2.2.1 0 (by simp)

lemma mnode_ne_zero {s : ℕ} (hs : s < m) : mnode m s ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma R12_gt {s : ℕ} (hs : s ≤ m) {x : Fin (2 * m + 1 + 1)} (h : R12 ea eb s x) : m - s < x.val := by
  rcases h with h | h <;> rw [h] <;> exact rt_gt ea eb s hs _

/-- Parents, once set, are never changed. -/
lemma pa_succ_of_ne {s : ℕ} (hs : s < m) {x : Fin (2 * m + 1 + 1)} (hx : pa ea eb s x ≠ 0) :
    pa ea eb (s + 1) x = pa ea eb s x := by
  rw [pa_succ, if_neg]
  rintro (h | h) <;> rw [h] at hx <;> exact hx ((inv ea eb s hs.le).2.2.2 _)

lemma pa_mono {s s' : ℕ} (hss : s ≤ s') (hs' : s' ≤ m) {x : Fin (2 * m + 1 + 1)} (hx : pa ea eb s x ≠ 0) :
    pa ea eb s' x = pa ea eb s x := by
  induction s', hss using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have e := ih (by omega)
    rw [pa_succ_of_ne ea eb (by omega) (by rw [e]; exact hx), e]

lemma pa_iter_mono {s s' : ℕ} (hss : s ≤ s') (hs' : s' ≤ m) (k : ℕ) {x : Fin (2 * m + 1 + 1)}
    (hx : (pa ea eb s)^[k] x ≠ 0) : (pa ea eb s')^[k] x = (pa ea eb s)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hx ⊢
    have hk : (pa ea eb s)^[k] x ≠ 0 := by
      intro h; rw [h, pa_zero_zero ea eb s (by omega)] at hx; exact hx rfl
    rw [ih hk, pa_mono ea eb hss hs' hx, Function.iterate_succ_apply']

/-- Every terminal reaches its current root by following parents. -/
theorem rt_reach (s : ℕ) (hs : s ≤ m) (i : Fin (m + 1)) : ∃ k, (pa ea eb s)^[k] (tnode i) = rt ea eb s i := by
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    have hk' : (pa ea eb (s + 1))^[k] (tnode i) = rt ea eb s i := by
      rw [pa_iter_mono ea eb (Nat.le_succ s) hs k (by rw [hk]; exact rt_ne_zero ea eb s (by omega) i), hk]
    rw [rt_succ]
    split_ifs with h
    · refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk', pa_succ, if_pos h]
    · exact ⟨k, hk'⟩

/-- Merged terminals stay merged. -/
lemma rt_succ_eq {s : ℕ} {i i' : Fin (m + 1)} (h : rt ea eb s i = rt ea eb s i') :
    rt ea eb (s + 1) i = rt ea eb (s + 1) i' := by
  rw [rt_succ, rt_succ, h]

lemma rt_mono_eq {s s' : ℕ} (hss : s ≤ s') {i i' : Fin (m + 1)} (h : rt ea eb s i = rt ea eb s i') :
    rt ea eb s' i = rt ea eb s' i' := by
  induction s', hss using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact rt_succ_eq ea eb ih

/-- After step `j`, the endpoints of edge `j` are merged. -/
lemma rt_edge {j s : ℕ} (hjs : j < s) : rt ea eb s (ext ea j) = rt ea eb s (ext eb j) := by
  refine rt_mono_eq ea eb hjs ?_
  rw [rt_succ, rt_succ, if_pos (show R12 ea eb j _ from Or.inl rfl),
    if_pos (show R12 ea eb j _ from Or.inr rfl)]

/-- Equal roots imply connectivity along the edges processed so far. -/
theorem rt_eq_reach (Gr : SimpleGraph (Fin (m + 1))) (s : ℕ) (hs : s ≤ m)
    (hG : ∀ j < s, Gr.Reachable (ext ea j) (ext eb j)) {i i' : Fin (m + 1)}
    (h : rt ea eb s i = rt ea eb s i') : Gr.Reachable i i' := by
  induction s generalizing i i' with
  | zero => rw [rt_zero, rt_zero] at h; rw [tnode_inj h]
  | succ s ih =>
    have ih' := fun {i i'} => ih (by omega) (fun j hj => hG j (by omega)) (i := i) (i' := i')
    have hgt := fun x => rt_gt ea eb s (by omega) x
    have hw : ∀ x, R12 ea eb s (rt ea eb s x) → Gr.Reachable x (ext ea s) := by
      rintro x (hx | hx)
      · exact ih' hx
      · exact (ih' hx).trans (hG s (by omega)).symm
    rw [rt_succ, rt_succ] at h
    split_ifs at h with h1 h2 h2
    · exact (hw i h1).trans (hw i' h2).symm
    · have := congrArg Fin.val h; have := hgt i'; simp at *; omega
    · have := congrArg Fin.val h; have := hgt i; simp at *; omega
    · exact ih' h

/-- The children of the node created at step `j` are among the two roots joined at step `j`. -/
theorem pa_child (s : ℕ) (hs : s ≤ m) (x : Fin (2 * m + 1 + 1)) (j : ℕ) (hj : j < s)
    (h : pa ea eb s x = mnode m j) : R12 ea eb j x := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [pa_succ] at h
    split_ifs at h with h1
    · have := congrArg Fin.val h; simp at this
      have : j = s := by omega
      subst this; exact h1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact ih (by omega) hj h
      · subst hj
        rcases (inv ea eb j (by omega)).2.1 x with h' | h' <;> rw [h] at h'
        · exact absurd h' (mnode_ne_zero (by omega))
        · simp at h'

/-- The node created at step `j` has the root `rt j (ea j)` as a child. -/
theorem par_child (j : ℕ) (hj : j < m) : par ea eb (rt ea eb j (ext ea j)) = mnode m j := by
  have h1 : pa ea eb (j + 1) (rt ea eb j (ext ea j)) = mnode m j := by
    rw [pa_succ, if_pos (show R12 ea eb j _ from Or.inl rfl)]
  unfold par
  rw [pa_mono ea eb (Nat.succ_le_of_lt hj) le_rfl (by rw [h1]; exact mnode_ne_zero hj), h1]

lemma par_lt (x : Fin (2 * m + 1 + 1)) (hx : x ≠ 0) : par ea eb x < x := by
  rcases (inv ea eb m le_rfl).2.1 x with h | h
  · unfold par; rw [h]; exact Fin.pos_iff_ne_zero.mpr hx
  · exact h.2.2

lemma par_val_le (x : Fin (2 * m + 1 + 1)) : (par ea eb x).val ≤ m := by
  rcases (inv ea eb m le_rfl).2.1 x with h | h
  · unfold par; rw [h]; simp
  · exact h.2.1

lemma rt_cases (s : ℕ) (hs : s ≤ m) (i : Fin (m + 1)) :
    rt ea eb s i = tnode i ∨ ∃ j < s, rt ea eb s i = mnode m j := by
  rcases ((inv ea eb s hs).1 i).1 with h | h
  · exact Or.inl h
  · right
    have := rt_gt ea eb s hs i
    refine ⟨m - (rt ea eb s i).val, by omega, Fin.ext ?_⟩
    simp; omega

end Merge

end MTSPGT

end
section

/-!
# Maximum spanning trees, merge orders, and the exchange argument

`IsMSTOrder g ea eb`: the pairs `(ea j, eb j)`, `j : Fin m`, are the `m` distinct edges of a spanning tree `R` of
the complete graph on `Fin (m+1)` which has maximum total weight `∑ g` among all spanning trees, listed with
non-increasing `g`. Existence is `exists_isMSTOrder`.

Main fact (`exists_common`): two terminals `a ≠ b` have a common ancestor in the merge tree, created at a step `j`
whose edge has `g(e_j) ≥ g(a, b)` (the maximum spanning tree property, via the exchange argument).
-/

open scoped Classical

namespace MTSPGT
open SimpleGraph

section Exch
variable {m : ℕ} (ea eb : Fin m → Fin (m + 1))

/-- The spanning tree `R` given by the edge list. -/
def edgeGraph : SimpleGraph (Fin (m + 1)) := fromEdgeSet (Set.range fun j => s(ea j, eb j))

/-- **Maximum spanning tree with a non-increasing edge order.** -/
structure IsMSTOrder (g : Sym2 (Fin (m + 1)) → ℝ) (ea eb : Fin m → Fin (m + 1)) : Prop where
  ne : ∀ j, ea j ≠ eb j
  inj : Function.Injective (fun j => s(ea j, eb j))
  tree : (edgeGraph ea eb).IsTree
  max : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree → ∑ e ∈ T.edgeFinset, g e ≤ ∑ j, g s(ea j, eb j)
  anti : ∀ i j : Fin m, i ≤ j → g s(ea j, eb j) ≤ g s(ea i, eb i)

lemma eq_of_reach {V β : Type*} {G : SimpleGraph V} (f : V → β) (h : ∀ u v, G.Adj u v → f u = f v) {a b : V}
    (hr : G.Reachable a b) : f a = f b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (h _ _ ha).trans ih

lemma reach_of_reach {V : Type*} {G G' : SimpleGraph V} (h : ∀ u v, G.Adj u v → G'.Reachable u v) {a b : V}
    (hr : G.Reachable a b) : G'.Reachable a b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (h _ _ ha).trans ih

lemma rt_final {g : Sym2 (Fin (m + 1)) → ℝ} (hM : IsMSTOrder g ea eb) (a b : Fin (m + 1)) :
    rt ea eb m a = rt ea eb m b := by
  refine eq_of_reach (G := edgeGraph ea eb) (rt ea eb m) ?_ (hM.tree.connected.preconnected a b)
  intro u v huv
  simp only [edgeGraph, fromEdgeSet_adj, Set.mem_range] at huv
  obtain ⟨⟨j, hj⟩, -⟩ := huv
  have e := rt_edge ea eb (s := m) j.isLt
  rw [ext_fin, ext_fin] at e
  rcases Sym2.eq_iff.mp hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e
  · exact e.symm

/-- **The exchange argument.** -/
theorem exchange {g : Sym2 (Fin (m + 1)) → ℝ} (hM : IsMSTOrder g ea eb) (j : ℕ) (hj : j < m)
    {a b : Fin (m + 1)} (hab : a ≠ b) (hne : rt ea eb j a ≠ rt ea eb j b)
    (ha : R12 ea eb j (rt ea eb j a)) (hb : R12 ea eb j (rt ea eb j b)) :
    g s(a, b) ≤ g s(ext ea j, ext eb j) := by
  set jj : Fin m := ⟨j, hj⟩ with hjj
  have hea : ext ea j = ea jj := ext_fin ea jj
  have heb : ext eb j = eb jj := ext_fin eb jj
  rw [hea, heb]
  by_cases hin : ∃ j', s(ea j', eb j') = s(a, b)
  · obtain ⟨j', hj'⟩ := hin
    rw [← hj']
    by_cases hlt : j'.val < j
    · exfalso
      have e := rt_edge ea eb (s := j) hlt
      rw [ext_fin, ext_fin] at e
      rcases Sym2.eq_iff.mp hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at e; exact hne e
      · rw [h1, h2] at e; exact hne e.symm
    · exact hM.anti jj j' (by rw [Fin.le_def]; simp [jj]; omega)
  · push Not at hin
    set E : Fin m → Sym2 (Fin (m + 1)) := fun j => s(ea j, eb j) with hE
    set F : Finset (Sym2 (Fin (m + 1))) := ((Finset.univ.image E).erase (E jj)) ∪ {s(a, b)} with hF
    set R' : SimpleGraph (Fin (m + 1)) := fromEdgeSet (↑F) with hR'
    have hEd : ∀ j, ¬ (E j).IsDiag := fun j => by simpa [E] using hM.ne j
    have habd : ¬ (s(a, b)).IsDiag := by simpa using hab
    have hedge : R'.edgeSet = ↑F := by
      rw [hR', edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      intro he
      simp only [hF, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at he
      rcases he with ⟨-, j, rfl⟩ | rfl
      · exact hEd j
      · exact habd
    have hnotin : s(a, b) ∉ (Finset.univ.image E).erase (E jj) := by
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, not_and, not_exists]
      exact fun _ j => hin j
    have hcard : F.card = m := by
      rw [hF, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotin),
        Finset.card_erase_of_mem (by simp), Finset.card_image_of_injective _ hM.inj]
      simp; omega
    have hadjR' : ∀ j', j' ≠ jj → R'.Adj (ea j') (eb j') := by
      intro j' hj'
      rw [hR', fromEdgeSet_adj]
      refine ⟨?_, hM.ne j'⟩
      simp only [hF, Finset.coe_union, Finset.coe_erase, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.coe_singleton, Set.mem_union, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
      exact Or.inl ⟨⟨j', rfl⟩, fun h => hj' (hM.inj h)⟩
    have hadjab : R'.Adj a b := by
      rw [hR', fromEdgeSet_adj]
      exact ⟨by simp [hF], hab⟩
    have hpre : ∀ j' < j, R'.Reachable (ext ea j') (ext eb j') := by
      intro j' hj'
      have h1 := ext_fin ea ⟨j', by omega⟩
      have h2 := ext_fin eb ⟨j', by omega⟩
      rw [h1, h2]
      exact (hadjR' _ (by intro h; rw [Fin.ext_iff] at h; simp [jj] at h; omega)).reachable
    have hreach := fun {i i'} => rt_eq_reach ea eb R' j hj.le hpre (i := i) (i' := i')
    have hpq : R'.Reachable (ea jj) (eb jj) := by
      rw [← hea, ← heb]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hne
      · exact (hreach ha).symm.trans (hadjab.reachable.trans (hreach hb))
      · exact (hreach hb).symm.trans (hadjab.symm.reachable.trans (hreach ha))
      · exact absurd (ha.trans hb.symm) hne
    have hconn : R'.Connected := by
      refine ⟨fun u v => reach_of_reach ?_ (hM.tree.connected.preconnected u v)⟩
      intro u v huv
      simp only [edgeGraph, fromEdgeSet_adj, Set.mem_range] at huv
      obtain ⟨⟨j', hj'⟩, -⟩ := huv
      have : R'.Reachable (ea j') (eb j') := by
        by_cases h : j' = jj
        · rw [h]; exact hpq
        · exact (hadjR' j' h).reachable
      rcases Sym2.eq_iff.mp hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact this
      · exact this.symm
    have htree : R'.IsTree := by
      rw [isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard]
      simp
    have hmax := hM.max R' htree
    replace hmax : ∑ e ∈ F, g e ≤ ∑ j, g s(ea j, eb j) := by
      convert hmax using 2
      ext e; simp only [edgeFinset, Set.mem_toFinset, hedge, Finset.mem_coe]
    rw [hF, Finset.sum_union (Finset.disjoint_singleton_right.mpr hnotin),
      Finset.sum_erase_eq_sub (by simp), Finset.sum_image (fun x _ y _ h => hM.inj h)] at hmax
    simp only [Finset.sum_singleton] at hmax
    change _ ≤ ∑ j, g (E j) at hmax
    have : g (E jj) = g s(ea jj, eb jj) := rfl
    linarith

/-- **Common ancestor.** Two distinct terminals have a common ancestor, created at a step `j` whose edge
`e_j` satisfies `g(a, b) ≤ g(e_j)`. -/
theorem exists_common {g : Sym2 (Fin (m + 1)) → ℝ} (hM : IsMSTOrder g ea eb) {a b : Fin (m + 1)} (hab : a ≠ b) :
    ∃ j < m, (∃ k, (par ea eb)^[k] (tnode a) = mnode m j) ∧ (∃ k, (par ea eb)^[k] (tnode b) = mnode m j) ∧
      g s(a, b) ≤ g s(ext ea j, ext eb j) := by
  have hex : ∃ s, rt ea eb s a = rt ea eb s b := ⟨m, rt_final ea eb hM a b⟩
  set s0 := Nat.find hex with hs0
  have hP : rt ea eb s0 a = rt ea eb s0 b := Nat.find_spec hex
  have hle : s0 ≤ m := Nat.find_min' hex (rt_final ea eb hM a b)
  have hpos : s0 ≠ 0 := by
    intro h; rw [h, rt_zero, rt_zero] at hP; exact hab (tnode_inj hP)
  obtain ⟨j, hj⟩ : ∃ j, s0 = j + 1 := ⟨s0 - 1, by omega⟩
  have hne : rt ea eb j a ≠ rt ea eb j b := Nat.find_min hex (by omega)
  rw [hj] at hP hle
  have hgt := fun x => rt_gt ea eb j (by omega) x
  rw [rt_succ, rt_succ] at hP
  have key : R12 ea eb j (rt ea eb j a) ∧ R12 ea eb j (rt ea eb j b) := by
    split_ifs at hP with h1 h2 h2
    · exact ⟨h1, h2⟩
    · have := congrArg Fin.val hP; have := hgt b; simp at *; omega
    · have := congrArg Fin.val hP; have := hgt a; simp at *; omega
    · exact absurd hP hne
  have hra : rt ea eb (j + 1) a = mnode m j := by rw [rt_succ, if_pos key.1]
  have hrb : rt ea eb (j + 1) b = mnode m j := by rw [rt_succ, if_pos key.2]
  refine ⟨j, by omega, ?_, ?_, exchange ea eb hM j (by omega) hab hne key.1 key.2⟩
  · obtain ⟨k, hk⟩ := rt_reach ea eb (j + 1) hle a
    refine ⟨k, ?_⟩
    unfold par
    rw [pa_iter_mono ea eb hle le_rfl k (by rw [hk, hra]; exact mnode_ne_zero (by omega)), hk, hra]
  · obtain ⟨k, hk⟩ := rt_reach ea eb (j + 1) hle b
    refine ⟨k, ?_⟩
    unfold par
    rw [pa_iter_mono ea eb hle le_rfl k (by rw [hk, hrb]; exact mnode_ne_zero (by omega)), hk, hrb]

end Exch

end MTSPGT

end
section

/-!
# Existence of a maximum spanning tree with a sorted edge list; the forest bound

* `exists_isMSTOrder`: for every `g`, a maximum spanning tree of the complete graph on `Fin (m+1)` exists
  (`Finset.exists_max_image` over all spanning trees), and its edges can be listed with non-increasing `g`
  (`List.mergeSort`).
* `forest_bound`: a nonempty set `F` of vertices contains at most `|F| - 1` edges of the tree `R`.
-/

open scoped Classical

namespace MTSPGT
open SimpleGraph

/-- A maximum spanning tree with a non-increasing edge list exists. -/
theorem exists_isMSTOrder {m : ℕ} (g : Sym2 (Fin (m + 1)) → ℝ) :
    ∃ ea eb : Fin m → Fin (m + 1), IsMSTOrder g ea eb := by
  set trees : Finset (SimpleGraph (Fin (m + 1))) := Finset.univ.filter (fun T => T.IsTree) with htrees
  have hne : trees.Nonempty := by
    obtain ⟨T, -, hT⟩ := (connected_top (V := Fin (m + 1))).exists_isTree_le
    exact ⟨T, by simp [htrees, hT]⟩
  obtain ⟨T0, hT0m, hT0max⟩ := Finset.exists_max_image trees (fun T => ∑ e ∈ T.edgeFinset, g e) hne
  have hT0 : T0.IsTree := by simpa [htrees] using hT0m
  set L := T0.edgeFinset.toList.mergeSort (fun e f => decide (g f ≤ g e)) with hL
  have hlen : L.length = m := by
    have := hT0.card_edgeFinset
    simp only [Fintype.card_fin] at this
    rw [hL, List.length_mergeSort, Finset.length_toList]; omega
  have hperm : L.Perm T0.edgeFinset.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : L.Pairwise (fun e f => decide (g f ≤ g e)) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; linarith)
      (fun a b => by simp; exact le_total _ _) _
  set E : Fin m → Sym2 (Fin (m + 1)) := fun j => L.get ⟨j.val, by omega⟩ with hE
  have hEmem : ∀ e, e ∈ Set.range E ↔ e ∈ T0.edgeFinset := by
    intro e
    rw [← Finset.mem_toList, ← hperm.mem_iff, List.mem_iff_get]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
  have hEinj : Function.Injective E := by
    intro i j h
    have := (List.Nodup.get_inj_iff hnodup).mp h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  have hout : ∀ j, s((E j).out.1, (E j).out.2) = E j := fun j => Quot.out_eq _
  refine ⟨fun j => (E j).out.1, fun j => (E j).out.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h
    have hm : E j ∈ T0.edgeFinset := (hEmem _).mp ⟨j, rfl⟩
    rw [mem_edgeFinset] at hm
    have := T0.not_isDiag_of_mem_edgeSet hm
    rw [← hout j] at this
    exact this (by simp [h])
  · intro i j h; simp only [hout] at h; exact hEinj h
  · have : edgeGraph (fun j => (E j).out.1) (fun j => (E j).out.2) = T0 := by
      ext u v
      simp only [edgeGraph, hout, fromEdgeSet_adj]
      rw [hEmem, mem_edgeFinset, mem_edgeSet]
      exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
    rw [this]; exact hT0
  · intro T hT
    simp only [hout]
    have h1 := hT0max T (by simp [htrees, hT])
    have h2 : ∑ e ∈ T0.edgeFinset, g e = ∑ j, g (E j) := by
      rw [← Finset.sum_image (fun x _ y _ h => hEinj h)]
      congr 1
      ext e; rw [← hEmem]; simp
    exact h1.trans h2.le
  · intro i j hij
    simp only [hout]
    rcases hij.lt_or_eq with h | h
    · have := List.pairwise_iff_get.mp hsorted ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa using h)
      simpa [E] using this
    · rw [h]

/-- **Forest bound.** -/
theorem forest_bound {m : ℕ} {g : Sym2 (Fin (m + 1)) → ℝ} {ea eb : Fin m → Fin (m + 1)}
    (hM : IsMSTOrder g ea eb) (F : Finset (Fin (m + 1))) (hF : F.Nonempty) :
    (Finset.univ.filter (fun j => ea j ∈ F ∧ eb j ∈ F)).card + 1 ≤ F.card := by
  obtain ⟨x0, hx0⟩ := hF
  set H := (edgeGraph ea eb).induce (F : Set (Fin (m + 1))) with hH
  have hHa : H.IsAcyclic := hM.tree.isAcyclic.induce _
  have : Nonempty (F : Set (Fin (m + 1))) := ⟨⟨x0, hx0⟩⟩
  obtain ⟨T, hHT, -, hT⟩ := (connected_top (V := (F : Set (Fin (m + 1))))).exists_isTree_le_of_le_of_isAcyclic
    le_top hHa
  have hcT := hT.card_edgeFinset
  have hcard : Fintype.card (F : Set (Fin (m + 1))) = F.card := by simp
  rw [hcard] at hcT
  rw [← hcT, add_le_add_iff_right]
  let f : Fin m → Sym2 (F : Set (Fin (m + 1))) := fun j =>
    if h : ea j ∈ F ∧ eb j ∈ F then s(⟨ea j, h.1⟩, ⟨eb j, h.2⟩) else s(⟨x0, hx0⟩, ⟨x0, hx0⟩)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    simp only [f, dif_pos hj]
    rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
    apply hHT
    simp only [hH, comap_adj, Function.Embedding.subtype_apply, edgeGraph, fromEdgeSet_adj]
    exact ⟨⟨j, rfl⟩, hM.ne j⟩
  · intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    simp only [f, dif_pos hi, dif_pos hj] at h
    have := congrArg (Sym2.map Subtype.val) h
    simp only [Sym2.map_mk] at this
    exact hM.inj this

end MTSPGT

end
section

open scoped Classical

namespace MTSPGT
open SimpleGraph

/-- A maximum spanning tree, listed in non-increasing order, is an `IsMSTOrder`. -/
theorem isMSTOrder_of_max {m : ℕ} (g : Sym2 (Fin (m + 1)) → ℝ) (T0 : SimpleGraph (Fin (m + 1)))
    (hT0 : T0.IsTree)
    (hT0max : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree → ∑ e ∈ T.edgeFinset, g e ≤ ∑ e ∈ T0.edgeFinset, g e) :
    ∃ ea eb : Fin m → Fin (m + 1), IsMSTOrder g ea eb ∧ edgeGraph ea eb = T0 := by
  set L := T0.edgeFinset.toList.mergeSort (fun e f => decide (g f ≤ g e)) with hL
  have hlen : L.length = m := by
    have := hT0.card_edgeFinset
    simp only [Fintype.card_fin] at this
    rw [hL, List.length_mergeSort, Finset.length_toList]; omega
  have hperm : L.Perm T0.edgeFinset.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : L.Pairwise (fun e f => decide (g f ≤ g e)) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; linarith)
      (fun a b => by simp; exact le_total _ _) _
  set E : Fin m → Sym2 (Fin (m + 1)) := fun j => L.get ⟨j.val, by omega⟩ with hE
  have hEmem : ∀ e, e ∈ Set.range E ↔ e ∈ T0.edgeFinset := by
    intro e
    rw [← Finset.mem_toList, ← hperm.mem_iff, List.mem_iff_get]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
  have hEinj : Function.Injective E := by
    intro i j h
    have := (List.Nodup.get_inj_iff hnodup).mp h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  have hout : ∀ j, s((E j).out.1, (E j).out.2) = E j := fun j => Quot.out_eq _
  have hgraph : edgeGraph (fun j => (E j).out.1) (fun j => (E j).out.2) = T0 := by
    ext u v
    simp only [edgeGraph, hout, fromEdgeSet_adj]
    rw [hEmem, mem_edgeFinset, mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  refine ⟨fun j => (E j).out.1, fun j => (E j).out.2, ⟨?_, ?_, ?_, ?_, ?_⟩, hgraph⟩
  · intro j h
    have hm : E j ∈ T0.edgeFinset := (hEmem _).mp ⟨j, rfl⟩
    rw [mem_edgeFinset] at hm
    have := T0.not_isDiag_of_mem_edgeSet hm
    rw [← hout j] at this
    exact this (by simp [h])
  · intro i j h; simp only [hout] at h; exact hEinj h
  · rw [hgraph]; exact hT0
  · intro T hT
    simp only [hout]
    have h1 := hT0max T hT
    have h2 : ∑ e ∈ T0.edgeFinset, g e = ∑ j, g (E j) := by
      rw [← Finset.sum_image (fun x _ y _ h => hEinj h)]
      congr 1
      ext e; rw [← hEmem]; simp
    exact h1.trans h2.le
  · intro i j hij
    simp only [hout]
    rcases hij.lt_or_eq with h | h
    · have := List.pairwise_iff_get.mp hsorted ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa using h)
      simpa [E] using this
    · rw [h]

/-- **Bottleneck paths in maximum spanning trees.** -/
theorem mst_path_bottleneck_pf {m : ℕ} (g : Sym2 (Fin (m + 1)) → ℝ) (R : SimpleGraph (Fin (m + 1)))
    (hR : R.IsTree)
    (hmax : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree → ∑ e ∈ T.edgeFinset, g e ≤ ∑ e ∈ R.edgeFinset, g e)
    (a b : Fin (m + 1)) : ∃ p : R.Walk a b, ∀ e ∈ p.edges, g s(a, b) ≤ g e := by
  by_cases hab : a = b
  · subst hab; exact ⟨Walk.nil, by simp⟩
  obtain ⟨ea, eb, hM, hRe⟩ := isMSTOrder_of_max g R hR hmax
  -- the first step at which a and b share a root
  have hex : ∃ s, rt ea eb s a = rt ea eb s b := ⟨m, rt_final ea eb hM a b⟩
  set s0 := Nat.find hex with hs0
  have hP : rt ea eb s0 a = rt ea eb s0 b := Nat.find_spec hex
  have hle : s0 ≤ m := Nat.find_min' hex (rt_final ea eb hM a b)
  have hpos : s0 ≠ 0 := by
    intro h; rw [h, rt_zero, rt_zero] at hP; exact hab (tnode_inj hP)
  obtain ⟨j, hj⟩ : ∃ j, s0 = j + 1 := ⟨s0 - 1, by omega⟩
  have hne : rt ea eb j a ≠ rt ea eb j b := Nat.find_min hex (by omega)
  rw [hj] at hP hle
  have hgt := fun x => rt_gt ea eb j (by omega) x
  have hP' := hP
  rw [rt_succ, rt_succ] at hP'
  have key : R12 ea eb j (rt ea eb j a) ∧ R12 ea eb j (rt ea eb j b) := by
    split_ifs at hP' with h1 h2 h2
    · exact ⟨h1, h2⟩
    · have := congrArg Fin.val hP'; have := hgt b; simp at *; omega
    · have := congrArg Fin.val hP'; have := hgt a; simp at *; omega
    · exact absurd hP' hne
  have hgab : g s(a, b) ≤ g s(ext ea j, ext eb j) :=
    exchange ea eb hM j (by omega) hab hne key.1 key.2
  -- the subgraph of heavy tree edges
  set H : SimpleGraph (Fin (m + 1)) := fromEdgeSet {e | e ∈ R.edgeSet ∧ g s(a, b) ≤ g e} with hH
  have hHR : H ≤ R := by
    intro u v huv
    simp only [hH, fromEdgeSet_adj, Set.mem_ofPred_eq] at huv
    exact huv.1.1
  have hreach : H.Reachable a b := by
    refine rt_eq_reach ea eb H (j + 1) hle ?_ hP
    intro i hi
    have him : i < m := by omega
    set ii : Fin m := ⟨i, him⟩
    rw [ext_fin ea ii, ext_fin eb ii]
    apply Adj.reachable
    simp only [hH, fromEdgeSet_adj, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, hM.ne ii⟩
    · rw [← hRe]; simp only [edgeGraph, mem_edgeSet, fromEdgeSet_adj, Set.mem_range]
      exact ⟨⟨ii, rfl⟩, hM.ne ii⟩
    · have h1 : g s(ext ea j, ext eb j) ≤ g s(ea ii, eb ii) := by
        rw [ext_fin ea ⟨j, by omega⟩, ext_fin eb ⟨j, by omega⟩]
        exact hM.anti ii ⟨j, by omega⟩ (by simp [ii, Fin.le_def]; omega)
      linarith
  obtain ⟨p⟩ := hreach
  refine ⟨p.mapLe hHR, ?_⟩
  intro e he
  rw [Walk.edges_mapLe_eq_edges] at he
  have := p.edges_subset_edgeSet he
  simp only [hH, edgeSet_fromEdgeSet, Set.mem_diff, Set.mem_ofPred_eq] at this
  exact this.1.2

end MTSPGT

end

open scoped Classical in
theorem solution {m : ℕ} (g : Sym2 (Fin (m + 1)) → ℝ) (R : SimpleGraph (Fin (m + 1)))
    (hR : R.IsTree)
    (hmax : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree → ∑ e ∈ T.edgeFinset, g e ≤ ∑ e ∈ R.edgeFinset, g e)
    (a b : Fin (m + 1)) : ∃ p : R.Walk a b, ∀ e ∈ p.edges, g s(a, b) ≤ g e :=
  MTSPGT.mst_path_bottleneck_pf g R hR hmax a b
