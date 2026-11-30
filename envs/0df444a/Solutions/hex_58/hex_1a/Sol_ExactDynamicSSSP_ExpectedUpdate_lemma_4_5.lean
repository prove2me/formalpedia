-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:17:12.958532+00:00
-- url     : https://prove2.me/submissions/b1976c00-2025-48be-bfb0-12dde542daed

import Mathlib
import Definitions.hex_38.hex_ca.Def_ExactDynamicSSSP_ExpectedUpdate_Graph

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GWalk

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem adj_iff_ewt_ne_top (G : WDigraph n) (x y : Fin n) : G.Adj x y ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.Adj WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false]
  · simp only [Option.isSome_some, ne_eq, true_iff]; exact ENNReal.coe_ne_top

theorem ewt_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.ewt x y = (w : ℝ≥0∞) := by
  unfold WDigraph.ewt; rw [h]

theorem adj_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.Adj x y := by
  unfold WDigraph.Adj; rw [h]; rfl

theorem walkWeight_cons_cons (G : WDigraph n) (x y : Fin n) (l : List (Fin n)) :
    G.walkWeight (x :: y :: l) = G.ewt x y + G.walkWeight (y :: l) := rfl

theorem isWalkFrom_singleton (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, h1.symm, h2.symm⟩

theorem isWalkFrom_cons_cons (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4⟩

theorem walk_ne_nil {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : l ≠ [] := h.1.1

theorem walk_eq_cons {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : ∃ t, l = a :: t := by
  cases l with
  | nil => exact absurd rfl (walk_ne_nil h)
  | cons c t =>
    have : c = a := by simpa using h.2.1
    exact ⟨t, by rw [this]⟩

theorem dist_le (G : WDigraph n) {a b : Fin n} {l : List (Fin n)} (h : G.IsWalkFrom a b l) :
    G.dist a b ≤ G.walkWeight l :=
  iInf₂_le l h

theorem walkWeight_le_cons (G : WDigraph n) (a : Fin n) (m : List (Fin n)) :
    G.walkWeight m ≤ G.walkWeight (a :: m) := by
  cases m with
  | nil => simp [WDigraph.walkWeight]
  | cons b m => rw [walkWeight_cons_cons]; exact le_add_self

theorem walkWeight_le_append (G : WDigraph n) (p q : List (Fin n)) :
    G.walkWeight q ≤ G.walkWeight (p ++ q) := by
  induction p with
  | nil => simp
  | cons a p ih => exact ih.trans (walkWeight_le_cons G a (p ++ q))

/-- Suffix of a walk starting at an occurrence of `c`. -/
theorem isWalkFrom_suffix (G : WDigraph n) {a b c : Fin n} (q : List (Fin n)) :
    ∀ (p : List (Fin n)), G.IsWalkFrom a b (p ++ c :: q) → G.IsWalkFrom c b (c :: q) := by
  intro p
  induction p generalizing a with
  | nil => intro h; exact ⟨h.1, rfl, h.2.2⟩
  | cons d p ih =>
    intro h
    cases p with
    | nil => exact ((isWalkFrom_cons_cons G a b d c q).1 h).2.2
    | cons e p =>
      have h' := ((isWalkFrom_cons_cons G a b d e (p ++ c :: q)).1 h).2.2
      exact ih h'

/-- Appending an arc at the end of a walk. -/
theorem isWalkFrom_append_single (G : WDigraph n) {b c : Fin n} (hbc : G.Adj b c) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G.IsWalkFrom a c (l ++ [c]) ∧ G.walkWeight (l ++ [c]) = G.walkWeight l + G.ewt b c := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons d l ih =>
    intro a h
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := (isWalkFrom_singleton G a b d).1 h
      subst h1 h2
      exact ⟨(isWalkFrom_cons_cons G _ _ _ _ []).2 ⟨rfl, hbc, (isWalkFrom_singleton G _ _ _).2 ⟨rfl, rfl⟩⟩,
        by simp [WDigraph.walkWeight]⟩
    | cons e l =>
      obtain ⟨rfl, hde, hw⟩ := (isWalkFrom_cons_cons G a b d e l).1 h
      obtain ⟨h1, h2⟩ := ih e hw
      refine ⟨(isWalkFrom_cons_cons G a c a e (l ++ [c])).2 ⟨rfl, hde, h1⟩, ?_⟩
      change G.ewt a e + G.walkWeight ((e :: l) ++ [c]) = G.ewt a e + G.walkWeight (e :: l) + G.ewt b c
      rw [h2, add_assoc]

/-- Triangle inequality: `d(a,c) ≤ d(a,b) + w(b,c)`. -/
theorem dist_le_dist_add_ewt (G : WDigraph n) (a b c : Fin n) :
    G.dist a c ≤ G.dist a b + G.ewt b c := by
  by_cases hbc : G.Adj b c
  · unfold WDigraph.dist
    rw [ENNReal.iInf_add]
    refine le_iInf fun l => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hl => ?_
    obtain ⟨h1, h2⟩ := isWalkFrom_append_single G hbc l a hl
    rw [← h2]
    exact iInf₂_le (l ++ [c]) h1
  · rw [(adj_iff_ewt_ne_top G b c).not, not_not] at hbc
    rw [hbc]; simp

/-- Every walk can be shortcut to a simple walk (no repeated vertex) of no larger weight. -/
theorem exists_nodup (G : WDigraph n) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      ∃ l', G.IsWalkFrom a b l' ∧ l'.Nodup ∧ G.walkWeight l' ≤ G.walkWeight l := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons c l ih =>
    intro a h
    cases l with
    | nil => exact ⟨[c], h, List.nodup_singleton c, le_rfl⟩
    | cons d l =>
      obtain ⟨rfl, hcd, hw⟩ := (isWalkFrom_cons_cons G a b c d l).1 h
      obtain ⟨r, hr, hrn, hrw⟩ := ih d hw
      by_cases hmem : a ∈ r
      · obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
        refine ⟨a :: q, isWalkFrom_suffix G q p hr, hrn.sublist (List.sublist_append_right p _), ?_⟩
        calc G.walkWeight (a :: q) ≤ G.walkWeight (p ++ a :: q) := walkWeight_le_append G p _
          _ ≤ G.walkWeight (d :: l) := hrw
          _ ≤ G.walkWeight (a :: d :: l) := walkWeight_le_cons G a _
      · obtain ⟨t, rfl⟩ := walk_eq_cons hr
        refine ⟨a :: d :: t, (isWalkFrom_cons_cons G a b a d t).2 ⟨rfl, hcd, hr⟩,
          List.nodup_cons.2 ⟨hmem, hrn⟩, ?_⟩
        rw [walkWeight_cons_cons, walkWeight_cons_cons]
        exact add_le_add le_rfl hrw

/-- Walks that never traverse the arc `u → v` are the same in two graphs agreeing off `u → v`. -/
theorem walk_transfer (G G' : WDigraph n) (u v : Fin n)
    (h : ∀ x y, ¬ (x = u ∧ y = v) → G'.wt x y = G.wt x y) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), ¬ [u, v] <:+: l →
      (G'.IsWalkFrom a b l ↔ G.IsWalkFrom a b l) ∧ G'.walkWeight l = G.walkWeight l := by
  intro l
  induction l with
  | nil => intro a _; simp [WDigraph.IsWalkFrom, WDigraph.IsWalk, WDigraph.walkWeight]
  | cons c l ih =>
    intro a hl
    cases l with
    | nil =>
      exact ⟨by simp only [isWalkFrom_singleton], rfl⟩
    | cons d l =>
      have hcd : ¬ (c = u ∧ d = v) := by
        rintro ⟨rfl, rfl⟩; exact hl (List.IsPrefix.isInfix ⟨l, rfl⟩)
      have hl' : ¬ [u, v] <:+: d :: l := fun hh => hl (List.infix_cons hh)
      obtain ⟨ih1, ih2⟩ := ih d hl'
      have hadj : G'.Adj c d ↔ G.Adj c d := by
        unfold WDigraph.Adj; rw [h c d hcd]
      have hewt : G'.ewt c d = G.ewt c d := by
        unfold WDigraph.ewt; rw [h c d hcd]
      rw [isWalkFrom_cons_cons, isWalkFrom_cons_cons, hadj, ih1, walkWeight_cons_cons,
        walkWeight_cons_cons, hewt, ih2]
      exact ⟨Iff.rfl, rfl⟩

/-- Pointwise smaller arc weights give pointwise smaller distances. -/
theorem dist_mono (G G' : WDigraph n) (hle : ∀ x y, G'.ewt x y ≤ G.ewt x y) (a b : Fin n) :
    G'.dist a b ≤ G.dist a b := by
  have key : ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G'.IsWalkFrom a b l ∧ G'.walkWeight l ≤ G.walkWeight l := by
    intro l
    induction l with
    | nil => intro a h; exact absurd rfl (walk_ne_nil h)
    | cons c l ih =>
      intro a h
      cases l with
      | nil =>
        exact ⟨(isWalkFrom_singleton G' a b c).2 ((isWalkFrom_singleton G a b c).1 h), le_rfl⟩
      | cons d l =>
        obtain ⟨rfl, hcd, hw⟩ := (isWalkFrom_cons_cons G a b c d l).1 h
        obtain ⟨h1, h2⟩ := ih d hw
        have hcd' : G'.Adj a d := by
          rw [adj_iff_ewt_ne_top] at hcd ⊢
          exact ne_top_of_le_ne_top hcd (hle a d)
        refine ⟨(isWalkFrom_cons_cons G' a b a d l).2 ⟨rfl, hcd', h1⟩, ?_⟩
        rw [walkWeight_cons_cons, walkWeight_cons_cons]
        exact add_le_add (hle a d) h2
  refine le_iInf₂ fun l hl => ?_
  obtain ⟨h1, h2⟩ := key l a hl
  exact (dist_le G' h1).trans h2

end ExactDynamicSSSP.ExpectedUpdate.GWalk

namespace ExactDynamicSSSP.ExpectedUpdate.GWalk

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem dec_ewt_le {G G' : WDigraph n} {u v : Fin n} (hupd : IsDecreasingUpdate G G' u v)
    (x y : Fin n) : G'.ewt x y ≤ G.ewt x y := by
  obtain ⟨_, hoff, w', hw', hcase⟩ := hupd
  by_cases hxy : x = u ∧ y = v
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [ewt_of_wt G' hw']
    rcases hcase with h | ⟨w, hw, hlt⟩
    · unfold WDigraph.ewt; rw [h]; exact le_top
    · rw [ewt_of_wt G hw]; exact_mod_cast hlt.le
  · unfold WDigraph.ewt; rw [hoff x y hxy]

theorem inc_ewt_le {G G' : WDigraph n} {u v : Fin n} (hupd : IsIncreasingUpdate G G' u v)
    (x y : Fin n) : G.ewt x y ≤ G'.ewt x y := by
  obtain ⟨_, hoff, w, hw, hcase⟩ := hupd
  by_cases hxy : x = u ∧ y = v
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [ewt_of_wt G hw]
    rcases hcase with h | ⟨w', hw', hlt⟩
    · unfold WDigraph.ewt; rw [h]; exact le_top
    · rw [ewt_of_wt G' hw']; exact_mod_cast hlt.le
  · unfold WDigraph.ewt; rw [hoff x y hxy]

theorem reach_of_infix {G : WDigraph n} {s p u v : Fin n} {l : List (Fin n)}
    (hl : G.IsWalkFrom s p l) (h : [u, v] <:+: l) : G.Reach v p := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨v :: b, @isWalkFrom_suffix n G s p v b (a ++ [u]) ?_⟩
  simpa using hl

theorem dec_dist_eq_of_not_reach {G G' : WDigraph n} {u v : Fin n}
    (hupd : IsDecreasingUpdate G G' u v) (s p : Fin n) (hp : ¬ G'.Reach v p) :
    G'.dist s p = G.dist s p := by
  refine le_antisymm (dist_mono G G' (dec_ewt_le hupd) s p) (le_iInf₂ fun l hl => ?_)
  have hni : ¬ [u, v] <:+: l := fun h => hp (reach_of_infix hl h)
  obtain ⟨h1, h2⟩ := walk_transfer G G' u v hupd.2.1 p l s hni
  rw [h2]; exact dist_le G (h1.1 hl)

theorem dec_le_of_via {G G' : WDigraph n} {u v : Fin n}
    (hupd : IsDecreasingUpdate G G' u v) (s x : Fin n)
    (hle : G.dist s x ≤ G'.viaDist s u v x) : G.dist s x ≤ G'.dist s x := by
  refine le_iInf₂ fun l hl => ?_
  obtain ⟨l', hl', hnd, hw⟩ := exists_nodup G' x l s hl
  refine le_trans ?_ hw
  by_cases hi : [u, v] <:+: l'
  · exact hle.trans (iInf₂_le l' ⟨hl', hnd, hi⟩)
  · obtain ⟨h1, h2⟩ := walk_transfer G G' u v hupd.2.1 x l' s hi
    rw [h2]; exact dist_le G (h1.1 hl')

theorem dist_le_viaDist (G : WDigraph n) (s u v x : Fin n) : G.dist s x ≤ G.viaDist s u v x :=
  le_iInf₂ fun _l hl => dist_le G hl.1

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) :
    ∀ k, anc par x (k + 1) = (par x).bind (fun y => anc par y k)
  | 0 => by
    show (some x).bind par = (par x).bind some
    simp
  | k + 1 => by
    rw [show anc par x (k + 1 + 1) = (anc par x (k + 1)).bind par from rfl, anc_succ' par x k,
      Option.bind_assoc]
    rfl

theorem chain_walk {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) : ∀ k x, anc par x k = some s →
      ∃ l, G.IsWalkFrom s x l ∧ G.walkWeight l ≤ G.dist s x ∧ ∀ z ∈ l, ∃ j, anc par x j = some z
  | 0, x, h => by
    have hxs : x = s := Option.some.inj h
    refine ⟨[x], (isWalkFrom_singleton G s x x).2 ⟨hxs.symm, rfl⟩, by simp [WDigraph.walkWeight], ?_⟩
    intro z hz
    rw [List.mem_singleton] at hz
    exact ⟨0, by rw [hz]; rfl⟩
  | k + 1, x, h => by
    rw [anc_succ'] at h
    cases hpx : par x with
    | none => rw [hpx] at h; simp at h
    | some y =>
      rw [hpx] at h
      obtain ⟨l, hl, hw, hz⟩ := chain_walk hT k y h
      obtain ⟨w, hwyx, hd⟩ := hT.tight x y hpx
      obtain ⟨h1, h2⟩ := isWalkFrom_append_single G (adj_of_wt G hwyx) l s hl
      refine ⟨l ++ [x], h1, ?_, ?_⟩
      · rw [h2, ewt_of_wt G hwyx, hd]; exact add_le_add hw le_rfl
      · intro z hz'
        rcases List.mem_append.1 hz' with hz' | hz'
        · obtain ⟨j, hj⟩ := hz z hz'
          exact ⟨j + 1, by rw [anc_succ', hpx]; exact hj⟩
        · rw [List.mem_singleton] at hz'
          exact ⟨0, by rw [hz']; rfl⟩

theorem mem_subtree_of {s : Fin n} {par : Fin n → Option (Fin n)} {v : Fin n}
    (hv : (par v).isSome) {x : Fin n} {k : ℕ} (h : anc par x k = some v) :
    x ∈ subtree s par v := by
  unfold subtree
  rw [if_pos (Or.inr hv)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, h⟩

theorem inc_dist_eq {G G' : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) {u v : Fin n} (htree : par v = some u)
    (hupd : IsIncreasingUpdate G G' u v) (p : Fin n) (hp : p ∉ subtree s par v) :
    G'.dist s p = G.dist s p := by
  refine le_antisymm ?_ (dist_mono G' G (inc_ewt_le hupd) s p)
  by_cases htop : G.dist s p = ⊤
  · rw [htop]; exact le_top
  obtain ⟨k, hk⟩ := hT.reaches_src p htop
  obtain ⟨l, hl, hw, hz⟩ := chain_walk hT k p hk
  have hni : ¬ [u, v] <:+: l := by
    intro hi
    obtain ⟨j, hj⟩ := hz v (hi.subset (by simp))
    exact hp (mem_subtree_of (by rw [htree]; rfl) hj)
  obtain ⟨h1, h2⟩ := walk_transfer G G' u v hupd.2.1 p l s hni
  calc G'.dist s p ≤ G'.walkWeight l := dist_le G' (h1.2 hl)
    _ = G.walkWeight l := h2
    _ ≤ G.dist s p := hw

end ExactDynamicSSSP.ExpectedUpdate.GWalk

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.GWalk in
theorem solution {n : ℕ} (G G' : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) (u v : Fin n) (htree : par v = some u)
    (hupd : IsIncreasingUpdate G G' u v) :
    ∀ x y (w : ℝ≥0), y ∈ subtree s par v → x ∉ subtree s par v → G'.wt x y = some w →
      G'.dist s x = G.dist s x ∧ G'.dist s y ≤ G.dist s x + (w : ℝ≥0∞) := by
  intro x y w _ hx hw
  have hxe := inc_dist_eq hT htree hupd x hx
  refine ⟨hxe, ?_⟩
  calc G'.dist s y ≤ G'.dist s x + G'.ewt x y := dist_le_dist_add_ewt G' s x y
    _ = G.dist s x + (w : ℝ≥0∞) := by rw [hxe, ewt_of_wt G' hw]
