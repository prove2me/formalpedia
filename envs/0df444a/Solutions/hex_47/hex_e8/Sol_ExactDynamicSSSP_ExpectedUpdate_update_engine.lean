-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.update_engine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:43:45.744562+00:00
-- url     : https://prove2.me/submissions/9a7e09e2-6819-4c14-8226-cf266a3ba638

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm
import Theorems.hex_31.hex_d7.Thm_ExactDynamicSSSP_ExpectedUpdate_fibHeap_spec

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem adj_iff_ewt_ne_top (G : WDigraph n) (x y : Fin n) : G.Adj x y ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.Adj WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false]
  · simp only [Option.isSome_some, ne_eq, true_iff]; exact ENNReal.coe_ne_top

theorem ewt_of_not_adj (G : WDigraph n) {x y : Fin n} (h : ¬ G.Adj x y) : G.ewt x y = ⊤ := by
  rw [adj_iff_ewt_ne_top, not_not] at h; exact h

theorem ewt_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.ewt x y = (w : ℝ≥0∞) := by
  unfold WDigraph.ewt; rw [h]

theorem adj_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.Adj x y := by
  unfold WDigraph.Adj; rw [h]; rfl

theorem exists_wt_of_adj (G : WDigraph n) {x y : Fin n} (h : G.Adj x y) :
    ∃ w, G.wt x y = some w ∧ G.ewt x y = (w : ℝ≥0∞) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  exact ⟨w, hw, ewt_of_wt G hw⟩

theorem adj_ne (G : WDigraph n) {x y : Fin n} (h : G.Adj x y) : x ≠ y := by
  rintro rfl
  unfold WDigraph.Adj at h; rw [G.loopless] at h; exact Bool.false_ne_true h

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

theorem dist_le (G : WDigraph n) {a b : Fin n} {l : List (Fin n)} (h : G.IsWalkFrom a b l) :
    G.dist a b ≤ G.walkWeight l :=
  iInf₂_le l h

theorem dist_self (G : WDigraph n) (a : Fin n) : G.dist a a = 0 := by
  refine le_antisymm ?_ (zero_le)
  have := dist_le G ((isWalkFrom_singleton G a a a).2 ⟨rfl, rfl⟩)
  simpa [WDigraph.walkWeight] using this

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

theorem dist_triangle (G : WDigraph n) (a b c : Fin n) :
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
  · rw [ewt_of_not_adj G hbc]; simp

theorem potential_le_walk (G : WDigraph n) (d : Fin n → ℝ≥0∞)
    (hf : ∀ x y, G.Adj x y → d y ≤ d x + G.ewt x y) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l → d b ≤ d a + G.walkWeight l := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons c l ih =>
    intro a h
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := (isWalkFrom_singleton G a b c).1 h
      subst h1 h2; simp [WDigraph.walkWeight]
    | cons e l =>
      obtain ⟨rfl, hae, hw⟩ := (isWalkFrom_cons_cons G a b c e l).1 h
      have := ih e hw
      rw [walkWeight_cons_cons]
      calc d b ≤ d e + G.walkWeight (e :: l) := this
        _ ≤ (d a + G.ewt a e) + G.walkWeight (e :: l) := add_le_add (hf a e hae) le_rfl
        _ = _ := by rw [add_assoc]

theorem potential_le_dist (G : WDigraph n) (d : Fin n → ℝ≥0∞) (s : Fin n) (hs : d s = 0)
    (hf : ∀ x y, G.Adj x y → d y ≤ d x + G.ewt x y) (b : Fin n) : d b ≤ G.dist s b := by
  refine le_iInf₂ fun l hl => ?_
  have := potential_le_walk G d hf b l s hl
  rwa [hs, zero_add] at this

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) :
    ∀ k, anc par x (k + 1) = (par x).bind (fun y => anc par y k)
  | 0 => by
    show (some x).bind par = (par x).bind some
    simp
  | k + 1 => by
    rw [show anc par x (k + 1 + 1) = (anc par x (k + 1)).bind par from rfl, anc_succ' par x k,
      Option.bind_assoc]
    rfl

theorem anc_zero (par : Fin n → Option (Fin n)) (x : Fin n) : anc par x 0 = some x := rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (a : ℕ) :
    ∀ b, anc par x (a + b) = (anc par x a).bind (fun t => anc par t b)
  | 0 => by simp [anc_zero]
  | b + 1 => by
    rw [← add_assoc, show anc par x (a + b + 1) = (anc par x (a + b)).bind par from rfl,
      anc_add par x a b, Option.bind_assoc]
    rfl

theorem dist_le_of_chain (G : WDigraph n) (s : Fin n) (d : Fin n → ℝ≥0∞)
    (par : Fin n → Option (Fin n))
    (hp : ∀ x y, par x = some y → G.Adj y x ∧ d y + G.ewt y x ≤ d x) :
    ∀ k x, anc par x k = some s → G.dist s x ≤ d x
  | 0, x, h => by
    have : x = s := Option.some.inj h
    subst this; rw [dist_self]; exact zero_le
  | k + 1, x, h => by
    rw [anc_succ'] at h
    cases hpx : par x with
    | none => rw [hpx] at h; simp at h
    | some y =>
      rw [hpx] at h
      have ih := dist_le_of_chain G s d par hp k y h
      obtain ⟨_, h2⟩ := hp x y hpx
      exact (dist_triangle G s y x).trans ((add_le_add ih le_rfl).trans h2)


theorem setArc_wt_of_ne (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0) {x y : Fin n}
    (h : ¬ (x = u ∧ y = v)) : (G.setArc u v o).wt x y = G.wt x y := by
  show (if x = u ∧ y = v ∧ u ≠ v then o else G.wt x y) = G.wt x y
  rw [if_neg]; tauto

theorem setArc_ewt_of_ne (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0) {x y : Fin n}
    (h : ¬ (x = u ∧ y = v)) : (G.setArc u v o).ewt x y = G.ewt x y := by
  unfold WDigraph.ewt; rw [setArc_wt_of_ne G u v o h]

theorem setArc_adj_of_ne (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0) {x y : Fin n}
    (h : ¬ (x = u ∧ y = v)) : (G.setArc u v o).Adj x y ↔ G.Adj x y := by
  unfold WDigraph.Adj; rw [setArc_wt_of_ne G u v o h]

theorem setArc_wt_self (G : WDigraph n) {u v : Fin n} (o : Option ℝ≥0) (huv : u ≠ v) :
    (G.setArc u v o).wt u v = o := by
  show (if u = u ∧ v = v ∧ u ≠ v then o else G.wt u v) = o
  rw [if_pos ⟨rfl, rfl, huv⟩]

theorem setArc_ewt_self_some (G : WDigraph n) {u v : Fin n} (w : ℝ≥0) (huv : u ≠ v) :
    (G.setArc u v (some w)).ewt u v = (w : ℝ≥0∞) :=
  ewt_of_wt _ (setArc_wt_self G (some w) huv)

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

structure TreeInv (G : WDigraph n) (s : Fin n) (d : Fin n → ℝ≥0∞) (par : Fin n → Option (Fin n)) :
    Prop where
  src : par s = none
  none_imp : ∀ x, par x = none → x = s ∨ d x = ⊤
  top_imp : ∀ x, d x = ⊤ → par x = none
  arc : ∀ x y, par x = some y → G.Adj y x ∧ d y + G.ewt y x ≤ d x
  reach : ∀ x, d x ≠ ⊤ → ∃ k, anc par x k = some s

theorem anc_le {G : WDigraph n} {d : Fin n → ℝ≥0∞} {par : Fin n → Option (Fin n)}
    (hp : ∀ x y, par x = some y → G.Adj y x ∧ d y + G.ewt y x ≤ d x) (x : Fin n) :
    ∀ k y, anc par x k = some y → d y ≤ d x
  | 0, y, h => by
    have : x = y := Option.some.inj h
    subst this; exact le_rfl
  | k + 1, y, h => by
    change (anc par x k).bind par = some y at h
    cases ht : anc par x k with
    | none => rw [ht] at h; simp at h
    | some t =>
      rw [ht] at h
      have h1 := anc_le hp x k t ht
      have h2 := (hp t y h).2
      exact (le_self_add.trans h2).trans h1

theorem anc_congr (par par' : Fin n → Option (Fin n)) (x : Fin n) :
    ∀ k, (∀ j < k, ∀ t, anc par x j = some t → par' t = par t) → anc par' x k = anc par x k
  | 0, _ => rfl
  | k + 1, h => by
    change (anc par' x k).bind par' = (anc par x k).bind par
    rw [anc_congr par par' x k (fun j hj t ht => h j (Nat.lt_succ_of_lt hj) t ht)]
    cases ht : anc par x k with
    | none => rfl
    | some t => exact h k (Nat.lt_succ_self k) t ht

theorem TreeInv.relax {G : WDigraph n} {s : Fin n} {d : Fin n → ℝ≥0∞}
    {par : Fin n → Option (Fin n)} (hT : TreeInv G s d par) {z y : Fin n} (hzy : G.Adj z y)
    (hlt : d z + G.ewt z y < d y) (hys : y ≠ s) :
    TreeInv G s (Function.update d y (d z + G.ewt z y)) (Function.update par y (some z)) := by
  have hzy' : z ≠ y := adj_ne G hzy
  have hdz : d z ≠ ⊤ := by
    intro h; rw [h, top_add] at hlt; exact (not_top_lt hlt)
  have hdy' : d z + G.ewt z y ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨kz, hkz⟩ := hT.reach z hdz
  have havoid : ∀ j t, anc par z j = some t → t ≠ y := by
    rintro j t ht rfl
    have := anc_le hT.arc z j t ht
    exact absurd (lt_of_le_of_lt this (le_self_add.trans_lt hlt)) (lt_irrefl _)
  have hz' : anc (Function.update par y (some z)) z kz = some s := by
    rw [anc_congr par _ z kz (fun j _ t ht => by rw [Function.update_of_ne (havoid j t ht)]), hkz]
  have hy' : anc (Function.update par y (some z)) y (kz + 1) = some s := by
    rw [anc_succ', Function.update_self]; exact hz'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne hys.symm]; exact hT.src
  · intro x hx
    by_cases hxy : x = y
    · subst hxy; simp at hx
    · rw [Function.update_of_ne hxy] at hx
      rw [Function.update_of_ne hxy]; exact hT.none_imp x hx
  · intro x hx
    by_cases hxy : x = y
    · subst hxy; rw [Function.update_self] at hx; exact absurd hx hdy'
    · rw [Function.update_of_ne hxy] at hx
      rw [Function.update_of_ne hxy]; exact hT.top_imp x hx
  · intro x t hx
    by_cases hxy : x = y
    · subst hxy
      rw [Function.update_self] at hx
      cases hx
      rw [Function.update_self, Function.update_of_ne hzy']
      exact ⟨hzy, le_rfl⟩
    · rw [Function.update_of_ne hxy] at hx
      rw [Function.update_of_ne hxy]
      obtain ⟨h1, h2⟩ := hT.arc x t hx
      refine ⟨h1, le_trans (add_le_add ?_ le_rfl) h2⟩
      by_cases hty : t = y
      · subst hty; rw [Function.update_self]; exact hlt.le
      · rw [Function.update_of_ne hty]
  · -- every old chain to `s` gives a new chain to `s`
    have key : ∀ k x, anc par x k = some s →
        ∃ k', anc (Function.update par y (some z)) x k' = some s := by
      intro k
      induction k with
      | zero => intro x hx; exact ⟨0, hx⟩
      | succ k ih =>
        intro x hx
        by_cases hxy : x = y
        · subst hxy; exact ⟨kz + 1, hy'⟩
        · rw [anc_succ'] at hx
          cases hpx : par x with
          | none => rw [hpx] at hx; simp at hx
          | some t =>
            rw [hpx] at hx
            obtain ⟨k', hk'⟩ := ih t hx
            refine ⟨k' + 1, ?_⟩
            rw [anc_succ', Function.update_of_ne hxy, hpx]; exact hk'
    intro x hx
    by_cases hxy : x = y
    · subst hxy; exact ⟨kz + 1, hy'⟩
    · rw [Function.update_of_ne hxy] at hx
      obtain ⟨k, hk⟩ := hT.reach x hx
      exact key k x hk

theorem TreeInv.dist_le {G : WDigraph n} {s : Fin n} {d : Fin n → ℝ≥0∞}
    {par : Fin n → Option (Fin n)} (hT : TreeInv G s d par) (x : Fin n) : G.dist s x ≤ d x := by
  by_cases hx : d x = ⊤
  · rw [hx]; exact le_top
  · obtain ⟨k, hk⟩ := hT.reach x hx
    exact dist_le_of_chain G s d par hT.arc k x hk

theorem TreeInv.final {G : WDigraph n} {s : Fin n} {d : Fin n → ℝ≥0∞}
    {par : Fin n → Option (Fin n)} (hT : TreeInv G s d par) (hs : d s = 0)
    (hf : ∀ x y, G.Adj x y → d y ≤ d x + G.ewt x y) :
    (∀ x, d x = G.dist s x) ∧ IsSPT G s par := by
  have hd : ∀ x, d x = G.dist s x := fun x =>
    le_antisymm (potential_le_dist G d s hs hf x) (hT.dist_le x)
  refine ⟨hd, ⟨hT.src, ?_, ?_, ?_⟩⟩
  · intro x
    constructor
    · intro h; rw [← hd]; exact hT.none_imp x h
    · rintro (rfl | h)
      · exact hT.src
      · exact hT.top_imp x (by rw [hd]; exact h)
  · intro x y hxy
    obtain ⟨h1, h2⟩ := hT.arc x y hxy
    obtain ⟨w, hw, hew⟩ := exists_wt_of_adj G h1
    refine ⟨w, hw, ?_⟩
    rw [← hd, ← hd, ← hew]
    exact le_antisymm (hf y x h1) h2
  · intro x hx
    exact hT.reach x (by rw [hd]; exact hx)

theorem TreeInv.of_spt {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (h : IsSPT G s par) : TreeInv G s (G.dist s) par := by
  refine ⟨h.src_none, fun x hx => (h.none_iff x).1 hx, fun x hx => (h.none_iff x).2 (Or.inr hx),
    ?_, h.reaches_src⟩
  intro x y hxy
  obtain ⟨w, hw, hd⟩ := h.tight x y hxy
  exact ⟨adj_of_wt G hw, by rw [ewt_of_wt G hw, hd]⟩

theorem TreeInv.mono {G G' : WDigraph n} {s : Fin n} {d : Fin n → ℝ≥0∞}
    {par : Fin n → Option (Fin n)} (hT : TreeInv G s d par)
    (hle : ∀ x y, G'.ewt x y ≤ G.ewt x y) : TreeInv G' s d par := by
  refine ⟨hT.src, hT.none_imp, hT.top_imp, ?_, hT.reach⟩
  intro x y hxy
  obtain ⟨h1, h2⟩ := hT.arc x y hxy
  refine ⟨?_, le_trans (add_le_add le_rfl (hle y x)) h2⟩
  rw [adj_iff_ewt_ne_top] at h1 ⊢
  exact ne_top_of_le_ne_top h1 (hle y x)

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

structure HeapSpec (Good : (n : ℕ) → FibHeap n → Prop) (Φ : (n : ℕ) → FibHeap n → ℕ) : Prop where
  empty : ∀ n, Good n FibHeap.empty
  idle : ∀ n (h : FibHeap n), Good n h → (∀ x, h.present x = false) →
        Φ n h = 0 ∧ h.deleteMin = (h, none, 1)
  ins : ∀ n (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞), Good n h → h.present x = false →
        Good n (h.insert x k).1 ∧ (h.insert x k).1.present = Function.update h.present x true ∧
        (h.insert x k).1.key = Function.update h.key x k ∧
        (h.insert x k).2 + Φ n (h.insert x k).1 ≤ Φ n h + 3
  dk : ∀ n (h : FibHeap n) (x : Fin n) (k : ℝ≥0∞), Good n h → h.present x = true → k ≤ h.key x →
        Good n (h.decreaseKey x k).1 ∧ (h.decreaseKey x k).1.present = h.present ∧
        (h.decreaseKey x k).1.key = Function.update h.key x k ∧
        (h.decreaseKey x k).2 + Φ n (h.decreaseKey x k).1 ≤ Φ n h + 10
  del : ∀ n (h : FibHeap n) (x : Fin n), Good n h → h.present x = true →
        ∃ z, h.deleteMin.2.1 = some z ∧ h.present z = true ∧
          (∀ y, h.present y = true → h.key z ≤ h.key y) ∧
          Good n h.deleteMin.1 ∧ h.deleteMin.1.present = Function.update h.present z false ∧
          h.deleteMin.1.key = h.key ∧
          h.deleteMin.2.2 + Φ n h.deleteMin.1 ≤
            Φ n h + 20 * (Nat.log 2 (Finset.univ.filter fun y => h.present y = true).card + 1)

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

theorem heap_relax (HS : HeapSpec Good Φ) (h : FibHeap n) (hG : Good n h) (y : Fin n) (k : ℝ≥0∞)
    (hk : h.present y = true → k ≤ h.key y) :
    Good n (if h.present y then h.decreaseKey y k else h.insert y k).1 ∧
    (if h.present y then h.decreaseKey y k else h.insert y k).1.present =
      Function.update h.present y true ∧
    (if h.present y then h.decreaseKey y k else h.insert y k).1.key = Function.update h.key y k ∧
    (if h.present y then h.decreaseKey y k else h.insert y k).2 +
      Φ n (if h.present y then h.decreaseKey y k else h.insert y k).1 ≤ Φ n h + 10 := by
  by_cases hp : h.present y = true
  · rw [if_pos hp]
    obtain ⟨h1, h2, h3, h4⟩ := HS.dk n h y k hG hp (hk hp)
    refine ⟨h1, ?_, h3, h4⟩
    rw [h2]; funext t; by_cases ht : t = y
    · subst ht; simp [hp]
    · simp [Function.update_of_ne ht]
  · rw [if_neg hp]
    have hp' : h.present y = false := by simpa using hp
    obtain ⟨h1, h2, h3, h4⟩ := HS.ins n h y k hG hp'
    exact ⟨h1, h2, h3, by omega⟩


theorem relaxArc_pos (allowed : Bool) (x y : Fin n) (ds : DS n) (c : ℕ) (P : Finset (Fin n))
    (E : Finset (Fin n × Fin n)) (hc : allowed = true ∧ ds.d x + ds.graph.ewt x y < ds.d y) :
    relaxArc allowed x y (ds, c, P, E) = (⟨ds.graph, ds.src, Function.update ds.d y (ds.d x + ds.graph.ewt x y),
     Function.update ds.par y (some x), ds.valid,
     (if ds.heap.present y then ds.heap.decreaseKey y (ds.d x + ds.graph.ewt x y)
      else ds.heap.insert y (ds.d x + ds.graph.ewt x y)).1⟩,
     c + 2 + (if ds.heap.present y then ds.heap.decreaseKey y (ds.d x + ds.graph.ewt x y)
      else ds.heap.insert y (ds.d x + ds.graph.ewt x y)).2,
     insert y P, insert (x, y) E) := by
  unfold relaxArc; rw [if_pos hc]

theorem relaxArc_neg (allowed : Bool) (x y : Fin n) (ds : DS n) (c : ℕ) (P : Finset (Fin n))
    (E : Finset (Fin n × Fin n)) (hc : ¬ (allowed = true ∧ ds.d x + ds.graph.ewt x y < ds.d y)) :
    relaxArc allowed x y (ds, c, P, E) = (ds, c + 1, P, insert (x, y) E) := by
  unfold relaxArc; rw [if_neg hc]

noncomputable def stepAcc (inc : Bool) (A : Finset (Fin n)) (ds : DS n) (S : Finset (Fin n)) (P : Finset (Fin n))
    (E : Finset (Fin n × Fin n)) (z : Fin n) : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n) :=
  (ds.graph.outList z).foldl
    (fun acc y => relaxArc (if inc then decide (y ∈ A ∧ y ∉ insert z S) else decide (y ≠ ds.src)) z y acc)
    ((⟨ds.graph, ds.src, ds.d, ds.par, if inc then Function.update ds.valid z true else ds.valid,
      ds.heap.deleteMin.1⟩ : DS n), 0, P, E)

theorem relaxLoop_some (inc : Bool) (A : Finset (Fin n)) (fuel : ℕ) (ds : DS n) (S : Finset (Fin n))
    (c : ℕ) (P : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (z : Fin n)
    (hz : ds.heap.deleteMin.2.1 = some z) :
    relaxLoop inc A (fuel + 1) ds S c P E =
      relaxLoop inc A fuel (stepAcc inc A ds S P E z).1 (insert z S)
        (c + ds.heap.deleteMin.2.2 + (if inc then 2 else 0) + (stepAcc inc A ds S P E z).2.1)
        (stepAcc inc A ds S P E z).2.2.1 (stepAcc inc A ds S P E z).2.2.2 := by
  rw [relaxLoop]; simp only [hz]; rfl

theorem relaxLoop_none (inc : Bool) (A : Finset (Fin n)) (fuel : ℕ) (ds : DS n) (S : Finset (Fin n))
    (c : ℕ) (P : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hz : ds.heap.deleteMin.2.1 = none) :
    relaxLoop inc A (fuel + 1) ds S c P E =
      ⟨⟨ds.graph, ds.src, ds.d, ds.par, ds.valid, ds.heap.deleteMin.1⟩, c + ds.heap.deleteMin.2.2, P, E⟩ := by
  rw [relaxLoop]; simp only [hz]


theorem mem_outList (G : WDigraph n) (x y : Fin n) : y ∈ G.outList x ↔ G.Adj x y := by
  simp [WDigraph.outList, List.mem_filter, List.mem_finRange]

theorem outList_length (G : WDigraph n) (x : Fin n) : (G.outList x).length = G.outDeg x := by
  have hnd : (G.outList x).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold WDigraph.outDeg
  congr 1
  ext y; simp [mem_outList]

def arcsOut (G : WDigraph n) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 ∈ S ∧ G.Adj e.1 e.2

theorem arcsOut_insert (G : WDigraph n) (S : Finset (Fin n)) (z : Fin n) :
    arcsOut G (insert z S) = arcsOut G S ∪ ((G.outList z).map (Prod.mk z)).toFinset := by
  ext ⟨a, b⟩
  simp only [arcsOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, List.mem_toFinset, List.mem_map, mem_outList, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact Or.inr ⟨b, h', rfl, rfl⟩
    · exact Or.inl ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨c, h, rfl, rfl⟩)
    · exact ⟨Or.inr h, h'⟩
    · exact ⟨Or.inl rfl, h⟩

theorem card_arcsOut (G : WDigraph n) (S : Finset (Fin n)) :
    (arcsOut G S).card = ∑ x ∈ S, G.outDeg x := by
  have : arcsOut G S = (S ×ˢ (Finset.univ : Finset (Fin n))).filter fun e => G.Adj e.1 e.2 := by
    ext ⟨a, b⟩; simp [arcsOut]
  rw [this, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold WDigraph.outDeg
  rw [Finset.card_filter]

theorem arcsOut_mono (G : WDigraph n) {S S' : Finset (Fin n)} (h : S ⊆ S') :
    arcsOut G S ⊆ arcsOut G S' := by
  intro e he
  simp only [arcsOut, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨h he.1, he.2⟩


structure FInv (Good : (n : ℕ) → FibHeap n → Prop) (Φ : (n : ℕ) → FibHeap n → ℕ)
    (G : WDigraph n) (s : Fin n) (T : Finset (Fin n)) (D : Fin n → ℝ≥0∞)
    (B₀ P₀ Pst S' : Finset (Fin n)) (z : Fin n) (Φ₁ : ℕ)
    (E₀ : Finset (Fin n × Fin n)) (done : List (Fin n))
    (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)) : Prop where
  graph : acc.1.graph = G
  src : acc.1.src = s
  good : Good n acc.1.heap
  key : ∀ y, acc.1.heap.present y = true → acc.1.heap.key y = acc.1.d y
  setl : ∀ x ∈ S', acc.1.heap.present x = false
  mono : ∀ x ∈ S', ∀ y, acc.1.heap.present y = true → acc.1.d x ≤ acc.1.d y
  monoz : ∀ x ∈ S', acc.1.d x ≤ acc.1.d z
  feas : ∀ x y, G.Adj x y → acc.1.heap.present x = false → (x ≠ z ∨ y ∈ done) →
    acc.1.d y ≤ acc.1.d x + G.ewt x y
  frozen : ∀ y, y ∉ T → acc.1.d y = G.dist s y
  tree : TreeInv G s acc.1.d acc.1.par
  plt : ∀ x ∈ acc.2.2.1, acc.1.d x < D x
  peq : ∀ x, x ∉ acc.2.2.1 → acc.1.d x = D x
  pres : ∀ y, acc.1.heap.present y = true → y ∈ acc.2.2.1 ∪ B₀
  PT : acc.2.2.1 ⊆ P₀ ∪ T
  Pmono : Pst ⊆ acc.2.2.1
  scan : acc.2.2.2 = E₀ ∪ (done.map (Prod.mk z)).toFinset
  cost : acc.2.1 + Φ n acc.1.heap ≤ Φ₁ + 12 * done.length

theorem FInv.step (HS : HeapSpec Good Φ) {G : WDigraph n} {s : Fin n} {T : Finset (Fin n)}
    {D : Fin n → ℝ≥0∞} {B₀ P₀ Pst S' : Finset (Fin n)} {z : Fin n} {Φ₁ : ℕ}
    {E₀ : Finset (Fin n × Fin n)} {done : List (Fin n)}
    {acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)}
    (hsT : s ∉ T) (y : Fin n) (hzy : G.Adj z y) (allowed : Bool)
    (hal1 : allowed = true → y ∈ T) (hal2 : allowed = false → y ∉ T ∨ y ∈ S')
    (hI : FInv Good Φ G s T D B₀ P₀ Pst S' z Φ₁ E₀ done acc) :
    FInv Good Φ G s T D B₀ P₀ Pst S' z Φ₁ E₀ (done ++ [y]) (relaxArc allowed z y acc) := by
  obtain ⟨⟨Gd, sd, d, par, valid, heap⟩, c, P, E⟩ := acc
  obtain rfl : Gd = G := hI.graph
  obtain rfl : sd = s := hI.src
  have hzy' : z ≠ y := adj_ne Gd hzy
  have hdist : Gd.dist sd z ≤ d z := hI.tree.dist_le z
  by_cases hc : allowed = true ∧ d z + Gd.ewt z y < d y
  · rw [relaxArc_pos allowed z y _ c P E hc]
    obtain ⟨hal, hlt⟩ := hc
    have hyT := hal1 hal
    have hys : y ≠ sd := fun h => hsT (h ▸ hyT)
    have hyS : y ∉ S' := fun h => absurd hlt (not_lt.2 ((hI.monoz y h).trans le_self_add))
    have hdyD : d y ≤ D y := by
      by_cases hyP : y ∈ P
      · exact (hI.plt y hyP).le
      · exact (hI.peq y hyP).le
    obtain ⟨hG1, hP1, hK1, hC1⟩ := heap_relax HS heap hI.good y (d z + Gd.ewt z y)
      (fun hp => by rw [hI.key y hp]; exact hlt.le)
    have hC0 := hI.cost
    have hsc := hI.scan
    simp only at hC0 hsc
    generalize (if heap.present y then heap.decreaseKey y (d z + Gd.ewt z y)
      else heap.insert y (d z + Gd.ewt z y)) = H at hG1 hP1 hK1 hC1 ⊢
    refine ⟨rfl, rfl, hG1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [hP1, hK1] at ht ⊢
      by_cases hty : t = y
      · subst hty; simp
      · rw [Function.update_of_ne hty] at ht ⊢; rw [Function.update_of_ne hty]
        exact hI.key t ht
    · intro x hx
      simp only [hP1]
      rw [Function.update_of_ne (by rintro rfl; exact hyS hx)]; exact hI.setl x hx
    · intro x hx t ht
      simp only [hP1] at ht ⊢
      have hxy : x ≠ y := by rintro rfl; exact hyS hx
      rw [Function.update_of_ne hxy]
      by_cases hty : t = y
      · subst hty; rw [Function.update_self]
        exact (hI.monoz x hx).trans le_self_add
      · rw [Function.update_of_ne hty] at ht ⊢; exact hI.mono x hx t ht
    · intro x hx
      simp only
      rw [Function.update_of_ne (by rintro rfl; exact hyS hx), Function.update_of_ne hzy']
      exact hI.monoz x hx
    · intro x t hxt hx hor
      simp only [hP1] at hx ⊢
      have hxy : x ≠ y := by rintro rfl; simp at hx
      rw [Function.update_of_ne hxy] at hx ⊢
      by_cases hty : t = y
      · subst hty; rw [Function.update_self]
        by_cases hxz : x = z
        · subst hxz; exact le_rfl
        · exact hlt.le.trans (hI.feas x t hxt hx (Or.inl hxz))
      · rw [Function.update_of_ne hty]
        refine hI.feas x t hxt hx ?_
        rcases hor with h | h
        · exact Or.inl h
        · right; simpa [hty] using h
    · intro t ht
      simp only
      rw [Function.update_of_ne (by rintro rfl; exact ht hyT)]; exact hI.frozen t ht
    · exact hI.tree.relax hzy hlt hys
    · intro x hx
      simp only at hx ⊢
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [Function.update_self]; exact hlt.trans_le hdyD
      · by_cases hxy : x = y
        · subst hxy; rw [Function.update_self]; exact hlt.trans_le hdyD
        · rw [Function.update_of_ne hxy]; exact hI.plt x hx
    · intro x hx
      simp only [Finset.mem_insert, not_or] at hx ⊢
      rw [Function.update_of_ne hx.1]; exact hI.peq x hx.2
    · intro t ht
      simp only [hP1] at ht ⊢
      by_cases hty : t = y
      · subst hty; simp
      · rw [Function.update_of_ne hty] at ht
        have := hI.pres t ht
        simp only [Finset.mem_union, Finset.mem_insert] at this ⊢; tauto
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union_right _ hyT
      · exact hI.PT hx
    · exact hI.Pmono.trans (Finset.subset_insert _ _)
    · simp only
      rw [hsc]; ext e; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
        List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto
    · simp only [List.length_append, List.length_singleton]
      omega
  · rw [relaxArc_neg allowed z y _ c P E hc]
    have hC0 := hI.cost
    have hsc := hI.scan
    simp only at hC0 hsc
    refine ⟨rfl, rfl, hI.good, hI.key, hI.setl, hI.mono, hI.monoz, ?_, hI.frozen, hI.tree, hI.plt,
      hI.peq, hI.pres, hI.PT, hI.Pmono, ?_, ?_⟩
    · intro x t hxt hx hor
      simp only at hx ⊢
      by_cases hxt' : x = z ∧ t = y
      · obtain ⟨rfl, rfl⟩ := hxt'
        cases hal : allowed
        · rcases hal2 hal with h | h
          · have hfr : d t = Gd.dist sd t := hI.frozen t h
            rw [hfr]
            exact (dist_triangle Gd sd x t).trans (add_le_add hdist le_rfl)
          · exact (hI.monoz t h).trans le_self_add
        · rw [hal] at hc
          exact not_lt.1 (fun h => hc ⟨rfl, h⟩)
      · refine hI.feas x t hxt hx ?_
        rcases hor with h | h
        · exact Or.inl h
        · by_cases hxz : x = z
          · right
            have : t ≠ y := fun h' => hxt' ⟨hxz, h'⟩
            simpa [this] using h
          · exact Or.inl hxz
    · simp only
      rw [hsc]; ext e; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
        List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      tauto
    · simp only [List.length_append, List.length_singleton]
      omega

theorem FInv.fold (HS : HeapSpec Good Φ) {G : WDigraph n} {s : Fin n} {T : Finset (Fin n)}
    {D : Fin n → ℝ≥0∞} {B₀ P₀ Pst S' : Finset (Fin n)} {z : Fin n} {Φ₁ : ℕ}
    {E₀ : Finset (Fin n × Fin n)} (hsT : s ∉ T) (al : Fin n → Bool)
    (hal1 : ∀ y, al y = true → y ∈ T) (hal2 : ∀ y, al y = false → y ∉ T ∨ y ∈ S') :
    ∀ (rest done : List (Fin n)) (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)),
      done ++ rest = G.outList z →
      FInv Good Φ G s T D B₀ P₀ Pst S' z Φ₁ E₀ done acc →
      FInv Good Φ G s T D B₀ P₀ Pst S' z Φ₁ E₀ (G.outList z)
        (rest.foldl (fun acc y => relaxArc (al y) z y acc) acc) := by
  intro rest
  induction rest with
  | nil => intro done acc h hI; simp only [List.append_nil] at h; subst h; exact hI
  | cons y rest ih =>
    intro done acc h hI
    have hy : y ∈ G.outList z := by rw [← h]; simp
    exact ih (done ++ [y]) _ (by rw [← h]; simp)
      (hI.step HS hsT y ((mem_outList G z y).1 hy) (al y) (hal1 y) (hal2 y))

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

structure LInv (Good : (n : ℕ) → FibHeap n → Prop) (Φ : (n : ℕ) → FibHeap n → ℕ)
    (G : WDigraph n) (s : Fin n) (T : Finset (Fin n)) (D : Fin n → ℝ≥0∞)
    (B₀ P₀ : Finset (Fin n)) (E₀ : Finset (Fin n × Fin n)) (C₀ : ℕ)
    (ds : DS n) (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n)) (E : Finset (Fin n × Fin n)) :
    Prop where
  graph : ds.graph = G
  src : ds.src = s
  good : Good n ds.heap
  key : ∀ y, ds.heap.present y = true → ds.heap.key y = ds.d y
  setl : ∀ x ∈ S, ds.heap.present x = false
  mono : ∀ x ∈ S, ∀ y, ds.heap.present y = true → ds.d x ≤ ds.d y
  feas : ∀ x y, G.Adj x y → ds.heap.present x = false → ds.d y ≤ ds.d x + G.ewt x y
  frozen : ∀ y, y ∉ T → ds.d y = G.dist s y
  tree : TreeInv G s ds.d ds.par
  plt : ∀ x ∈ P, ds.d x < D x
  peq : ∀ x, x ∉ P → ds.d x = D x
  pres : ∀ y, ds.heap.present y = true → y ∈ P ∪ B₀
  PT : P ⊆ P₀ ∪ T
  SP : S ⊆ P ∪ B₀
  scan : E = E₀ ∪ arcsOut G S
  cost : c + Φ n ds.heap ≤
    C₀ + S.card * (22 + 20 * Nat.log 2 (P ∪ B₀).card) + 12 * ∑ x ∈ S, G.outDeg x

theorem loop_spec (HS : HeapSpec Good Φ) {G : WDigraph n} {s : Fin n} {T : Finset (Fin n)}
    {D : Fin n → ℝ≥0∞} {B₀ P₀ : Finset (Fin n)} {E₀ : Finset (Fin n × Fin n)} {C₀ : ℕ}
    (inc : Bool) (A : Finset (Fin n)) (hsT : s ∉ T)
    (hal : ∀ (S' : Finset (Fin n)) (y : Fin n),
      ((if inc then decide (y ∈ A ∧ y ∉ S') else decide (y ≠ s)) = true → y ∈ T) ∧
      ((if inc then decide (y ∈ A ∧ y ∉ S') else decide (y ≠ s)) = false → y ∉ T ∨ y ∈ S')) :
    ∀ (fuel : ℕ) (ds : DS n) (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n))
      (E : Finset (Fin n × Fin n)),
      LInv Good Φ G s T D B₀ P₀ E₀ C₀ ds S c P E → n + 1 ≤ fuel + S.card →
      ∃ S' c', LInv Good Φ G s T D B₀ P₀ E₀ C₀ (relaxLoop inc A fuel ds S c P E).ds S' c'
          (relaxLoop inc A fuel ds S c P E).processed (relaxLoop inc A fuel ds S c P E).scanned ∧
        (∀ x, (relaxLoop inc A fuel ds S c P E).ds.heap.present x = false) ∧
        (relaxLoop inc A fuel ds S c P E).cost = c' + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ds S c P E _ hf
    exfalso
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  | succ fuel ih =>
    intro ds S c P E hI hf
    obtain ⟨Gd, sd, d, par, valid, heap⟩ := ds
    obtain rfl : Gd = G := hI.graph
    obtain rfl : sd = s := hI.src
    by_cases hne : ∃ x, heap.present x = true
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨z, hz, hzp, hmin, hG', hP', hK', hC'⟩ := HS.del n heap x hI.good hx
      rw [relaxLoop_some inc A fuel _ S c P E z hz]
      have hzS : z ∉ S := by
        intro h; have := hI.setl z h; simp only at this; rw [hzp] at this; exact absurd this (by simp)
      have hkey := hI.key
      have hmono := hI.mono
      simp only at hkey hmono
      have hF0 : FInv Good Φ Gd sd T D B₀ P₀ P (insert z S) z (Φ n heap.deleteMin.1) E []
          ((⟨Gd, sd, d, par, if inc then Function.update valid z true else valid,
            heap.deleteMin.1⟩ : DS n), 0, P, E) := by
        refine ⟨rfl, rfl, hG', ?_, ?_, ?_, ?_, ?_, hI.frozen, hI.tree, hI.plt, hI.peq, ?_, hI.PT,
          subset_rfl, by simp, by simp⟩
        · intro t ht
          simp only [hP', hK'] at ht ⊢
          have htz : t ≠ z := by rintro rfl; simp at ht
          rw [Function.update_of_ne htz] at ht
          exact hkey t ht
        · intro t ht
          simp only [hP']
          by_cases htz : t = z
          · subst htz; simp
          · rw [Function.update_of_ne htz]
            exact hI.setl t ((Finset.mem_insert.1 ht).resolve_left htz)
        · intro t ht y hy
          simp only [hP'] at hy ⊢
          have hyz : y ≠ z := by rintro rfl; simp at hy
          rw [Function.update_of_ne hyz] at hy
          rcases Finset.mem_insert.1 ht with rfl | ht
          · rw [← hkey t hzp, ← hkey y hy]; exact hmin y hy
          · exact hmono t ht y hy
        · intro t ht
          simp only
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact le_rfl
          · exact hmono t ht z hzp
        · intro t y hty ht hor
          simp only [hP'] at ht ⊢
          have htz : t ≠ z := by
            rcases hor with h | h
            · exact h
            · simp at h
          rw [Function.update_of_ne htz] at ht
          exact hI.feas t y hty ht
        · intro t ht
          simp only [hP'] at ht
          have htz : t ≠ z := by rintro rfl; simp at ht
          rw [Function.update_of_ne htz] at ht
          exact hI.pres t ht
      have hF := FInv.fold HS hsT (fun y => if inc then decide (y ∈ A ∧ y ∉ insert z S)
          else decide (y ≠ sd)) (fun y => (hal (insert z S) y).1) (fun y => (hal (insert z S) y).2)
        (Gd.outList z) [] _ rfl hF0
      have hacc : FInv Good Φ Gd sd T D B₀ P₀ P (insert z S) z (Φ n heap.deleteMin.1) E
          (Gd.outList z) (stepAcc inc A ⟨Gd, sd, d, par, valid, heap⟩ S P E z) := hF
      generalize stepAcc inc A ⟨Gd, sd, d, par, valid, heap⟩ S P E z = acc at hacc ⊢
      obtain ⟨ds', c₁, P', E'⟩ := acc
      have hPP : (P ∪ B₀).card ≤ (P' ∪ B₀).card :=
        Finset.card_le_card (Finset.union_subset_union hacc.Pmono subset_rfl)
      have hcnt : (Finset.univ.filter fun y => heap.present y = true).card ≤ (P ∪ B₀).card :=
        Finset.card_le_card (fun y hy => hI.pres y (by simpa using hy))
      have hL1 := Nat.log_mono_right (b := 2) hcnt
      have hL2 := Nat.log_mono_right (b := 2) hPP
      have hL : ∀ N, (N : ℕ) * (22 + 20 * Nat.log 2 (P ∪ B₀).card) ≤
          N * (22 + 20 * Nat.log 2 (P' ∪ B₀).card) := fun N =>
        Nat.mul_le_mul_left _ (by omega)
      have hLI : LInv Good Φ Gd sd T D B₀ P₀ E₀ C₀ ds' (insert z S)
          (c + heap.deleteMin.2.2 + (if inc then 2 else 0) + c₁) P' E' := by
        have hzP : z ∈ P' ∪ B₀ := by
          have := hI.pres z hzp
          simp only [Finset.mem_union] at this ⊢
          rcases this with h | h
          · exact Or.inl (hacc.Pmono h)
          · exact Or.inr h
        refine ⟨hacc.graph, hacc.src, hacc.good, hacc.key, hacc.setl, hacc.mono, ?_, hacc.frozen,
          hacc.tree, hacc.plt, hacc.peq, hacc.pres, hacc.PT, ?_, ?_, ?_⟩
        · intro t y hty ht
          refine hacc.feas t y hty ht ?_
          by_cases htz : t = z
          · subst htz; exact Or.inr ((mem_outList _ _ _).2 hty)
          · exact Or.inl htz
        · intro t ht
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact hzP
          · exact Finset.union_subset_union hacc.Pmono subset_rfl (hI.SP ht)
        · have h1 := hacc.scan
          have h2 := hI.scan
          simp only at h1 h2
          rw [h1, h2, arcsOut_insert, Finset.union_assoc]
        · have h1 := hacc.cost
          have h2 := hI.cost
          simp only at h1 h2
          rw [outList_length] at h1
          rw [Finset.card_insert_of_notMem hzS, Finset.sum_insert hzS]
          have h3 := hL S.card
          have hcert : (if inc then 2 else 0) ≤ 2 := by split <;> omega
          have e1 : (S.card + 1) * (22 + 20 * Nat.log 2 (P' ∪ B₀).card) =
              S.card * (22 + 20 * Nat.log 2 (P' ∪ B₀).card) + (22 + 20 * Nat.log 2 (P' ∪ B₀).card) := by
            ring
          rw [e1]
          generalize S.card * (22 + 20 * Nat.log 2 (P' ∪ B₀).card) = X at h3 ⊢
          generalize S.card * (22 + 20 * Nat.log 2 (P ∪ B₀).card) = Y at h3 h2
          omega
      obtain ⟨S'', c'', h1, h2, h3⟩ := ih ds' (insert z S) _ P' E' hLI
        (by rw [Finset.card_insert_of_notMem hzS]; omega)
      exact ⟨S'', c'', h1, h2, h3⟩
    · have hnp : ∀ x, heap.present x = false := fun x => by
        cases h : heap.present x
        · rfl
        · exact absurd ⟨x, h⟩ hne
      obtain ⟨hΦ, hdm⟩ := HS.idle n heap hI.good hnp
      rw [relaxLoop_none inc A fuel _ S c P E (by simp only; rw [hdm])]
      simp only [hdm]
      exact ⟨S, c, hI, hnp, rfl⟩

theorem LInv.final {G : WDigraph n} {s : Fin n} {T : Finset (Fin n)}
    {D : Fin n → ℝ≥0∞} {B₀ P₀ : Finset (Fin n)} {E₀ : Finset (Fin n × Fin n)} {C₀ : ℕ}
    {ds : DS n} {S : Finset (Fin n)} {c : ℕ} {P : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hI : LInv Good Φ G s T D B₀ P₀ E₀ C₀ ds S c P E) (hnp : ∀ x, ds.heap.present x = false)
    (hsT : s ∉ T) : (∀ x, ds.d x = G.dist s x) ∧ IsSPT G s ds.par :=
  hI.tree.final (by rw [hI.frozen s hsT, dist_self]) (fun x y hxy => hI.feas x y hxy (hnp x))

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

theorem arcsOut_subset_arcs (G : WDigraph n) (S : Finset (Fin n)) : arcsOut G S ⊆ G.arcs := by
  intro e he
  simp only [arcsOut, WDigraph.arcs, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.2

theorem sum_outDeg_le_numArcs (G : WDigraph n) (S : Finset (Fin n)) :
    ∑ x ∈ S, G.outDeg x ≤ G.numArcs := by
  rw [← card_arcsOut]; exact Finset.card_le_card (arcsOut_subset_arcs G S)

theorem phi_empty (HS : HeapSpec Good Φ) (n : ℕ) : Φ n (FibHeap.empty : FibHeap n) = 0 :=
  (HS.idle n _ (HS.empty n) (fun _ => rfl)).1

theorem initDS_spec (HS : HeapSpec Good Φ) (G : WDigraph n) (s : Fin n) :
    (initDS G s).ds.graph = G ∧ (initDS G s).ds.src = s ∧ Good n (initDS G s).ds.heap ∧
    (∀ x, (initDS G s).ds.heap.present x = false) ∧
    (∀ x, (initDS G s).ds.d x = G.dist s x) ∧ IsSPT G s (initDS G s).ds.par ∧
    (initDS G s).cost ≤ 4 + n * (22 + 20 * Nat.log 2 n) + 13 * G.numArcs + n := by
  obtain ⟨hG, hP, hK, hC⟩ := HS.ins n FibHeap.empty s 0 (HS.empty n) rfl
  have hΦ0 := phi_empty HS n
  set hi := (FibHeap.empty : FibHeap n).insert s 0 with hhi
  have hpres : ∀ t, hi.1.present t = true → t = s := by
    intro t ht
    rw [hP] at ht
    by_cases hts : t = s
    · exact hts
    · rw [Function.update_of_ne hts] at ht; exact absurd ht (by simp [FibHeap.empty])
  have hI : LInv Good Φ G s (Finset.univ.erase s) (fun _ => ⊤) {s} {s} ∅ 3
      (⟨G, s, Function.update (fun _ => ⊤) s 0, fun _ => none, fun _ => true, hi.1⟩ : DS n)
      ∅ hi.2 {s} ∅ := by
    refine ⟨rfl, rfl, hG, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
    · intro t ht
      have := hpres t ht; subst this
      simp only [hK, Function.update_self]
    · intro x y _ hx
      simp only
      have hxs : x ≠ s := by
        rintro rfl
        rw [hP, Function.update_self] at hx; exact absurd hx (by simp)
      rw [Function.update_of_ne hxs, top_add]; exact le_top
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hy
      subst hy; simp only [Function.update_self, dist_self]
    · refine ⟨rfl, ?_, fun _ _ => rfl, fun _ _ h => by simp at h, ?_⟩
      · intro x _
        by_cases hxs : x = s
        · exact Or.inl hxs
        · right; simp only; rw [Function.update_of_ne hxs]
      · intro x hx
        by_cases hxs : x = s
        · subst hxs; exact ⟨0, rfl⟩
        · simp only at hx; rw [Function.update_of_ne hxs] at hx; exact absurd rfl hx
    · intro x hx
      simp only [Finset.mem_singleton] at hx; subst hx
      simp
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      simp only; rw [Function.update_of_ne hx]
    · intro t ht
      have := hpres t ht; subst this; simp
    · intro x hx
      simp only [Finset.mem_singleton] at hx; subst hx; simp
    · ext e; simp [arcsOut]
    · simp only [Finset.card_empty, zero_mul, add_zero, Finset.sum_empty, mul_zero]
      omega
  have hal : ∀ (S' : Finset (Fin n)) (y : Fin n),
      ((if false = true then decide (y ∈ (∅ : Finset (Fin n)) ∧ y ∉ S') else decide (y ≠ s)) = true →
        y ∈ Finset.univ.erase s) ∧
      ((if false = true then decide (y ∈ (∅ : Finset (Fin n)) ∧ y ∉ S') else decide (y ≠ s)) = false →
        y ∉ Finset.univ.erase s ∨ y ∈ S') := by
    intro S' y
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq, decide_eq_false_iff_not, not_not,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨id, fun h => Or.inl h⟩
  obtain ⟨S', c', hL, hnp, hcost⟩ := loop_spec HS false ∅ (by simp) hal (n + 1) _ ∅ hi.2 {s} ∅ hI
    (by simp)
  have hfin := hL.final hnp (by simp)
  refine ⟨hL.graph, hL.src, hL.good, hnp, hfin.1, hfin.2, ?_⟩
  show (relaxLoop false ∅ (n + 1) _ ∅ hi.2 {s} ∅).cost + G.numArcs + n ≤ _
  rw [hcost]
  have h1 := hL.cost
  have hS : S'.card ≤ n := by simpa using Finset.card_le_univ S'
  have hPc : ((relaxLoop false ∅ (n + 1)
      (⟨G, s, Function.update (fun _ => ⊤) s 0, fun _ => none, fun _ => true, hi.1⟩ : DS n)
      ∅ hi.2 {s} ∅).processed ∪ {s}).card ≤ n := by
    have := Finset.card_le_univ ((relaxLoop false ∅ (n + 1)
      (⟨G, s, Function.update (fun _ => ⊤) s 0, fun _ => none, fun _ => true, hi.1⟩ : DS n)
      ∅ hi.2 {s} ∅).processed ∪ {s})
    simpa only [Fintype.card_fin] using this
  have hlog := Nat.log_mono_right (b := 2) hPc
  have h2 : S'.card * (22 + 20 * Nat.log 2 ((relaxLoop false ∅ (n + 1)
      (⟨G, s, Function.update (fun _ => ⊤) s 0, fun _ => none, fun _ => true, hi.1⟩ : DS n)
      ∅ hi.2 {s} ∅).processed ∪ {s}).card) ≤ n * (22 + 20 * Nat.log 2 n) :=
    Nat.mul_le_mul hS (by omega)
  have h3 := sum_outDeg_le_numArcs G S'
  generalize S'.card * (22 + 20 * Nat.log 2 ((relaxLoop false ∅ (n + 1)
      (⟨G, s, Function.update (fun _ => ⊤) s 0, fun _ => none, fun _ => true, hi.1⟩ : DS n)
      ∅ hi.2 {s} ∅).processed ∪ {s}).card) = X at h1 h2
  omega

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

structure SInv (Good : (n : ℕ) → FibHeap n → Prop) (ds : DS n) : Prop where
  good : Good n ds.heap
  np : ∀ x, ds.heap.present x = false
  exact : ∀ x, ds.d x = ds.graph.dist ds.src x
  spt : IsSPT ds.graph ds.src ds.par

theorem decUpdate_src (ds : DS n) (u v : Fin n) (w' : ℝ≥0) (isInsert : Bool) (h : v = ds.src) :
    decUpdate ds u v w' isInsert = ⟨⟨ds.graph.setArc u v (some w'), ds.src, ds.d, ds.par, ds.valid, ds.heap⟩,
      if isInsert then 2 else 1, ∅, ∅⟩ := by
  unfold decUpdate; rw [if_pos h]

theorem decUpdate_nolt (ds : DS n) (u v : Fin n) (w' : ℝ≥0) (isInsert : Bool) (h : v ≠ ds.src)
    (h2 : ¬ ds.d u + (w' : ℝ≥0∞) < ds.d v) :
    decUpdate ds u v w' isInsert = ⟨⟨ds.graph.setArc u v (some w'), ds.src, ds.d, ds.par, ds.valid, ds.heap⟩,
      (if isInsert then 2 else 1) + 1, ∅, ∅⟩ := by
  unfold decUpdate; rw [if_neg h, if_neg h2]

theorem decUpdate_lt (ds : DS n) (u v : Fin n) (w' : ℝ≥0) (isInsert : Bool) (h : v ≠ ds.src)
    (h2 : ds.d u + (w' : ℝ≥0∞) < ds.d v) :
    decUpdate ds u v w' isInsert = relaxLoop false ∅ (n + 1)
      ⟨ds.graph.setArc u v (some w'), ds.src, Function.update ds.d v (ds.d u + w'),
        Function.update ds.par v (some u), ds.valid, (ds.heap.insert v (ds.d u + w')).1⟩
      ∅ ((if isInsert then 2 else 1) + 2 + (ds.heap.insert v (ds.d u + w')).2) {v} ∅ := by
  unfold decUpdate; rw [if_neg h, if_pos h2]

theorem chain_avoid_dist {G G' : WDigraph n} {s u v : Fin n} {par : Fin n → Option (Fin n)}
    (hag : ∀ x y, ¬ (x = u ∧ y = v) → G'.wt x y = G.wt x y) (hT : IsSPT G' s par) :
    ∀ k x, anc par x k = some s → (∀ j, anc par x j = some v → par v ≠ some u) →
      G.dist s x ≤ G'.dist s x
  | 0, x, h, _ => by
    have : x = s := Option.some.inj h
    subst this; rw [dist_self]; exact zero_le
  | k + 1, x, h, hav => by
    rw [anc_succ'] at h
    cases hpx : par x with
    | none => rw [hpx] at h; simp at h
    | some y =>
      rw [hpx] at h
      have ih := chain_avoid_dist hag hT k y h (fun j hj => hav (j + 1) (by rw [anc_succ', hpx]; exact hj))
      obtain ⟨w, hw, hd⟩ := hT.tight x y hpx
      have hne : ¬ (y = u ∧ x = v) := by
        rintro ⟨rfl, rfl⟩; exact hav 0 rfl hpx
      have hwG : G.wt y x = some w := by rw [← hag y x hne]; exact hw
      rw [hd]
      exact (dist_triangle G s y x).trans (by rw [ewt_of_wt G hwG]; exact add_le_add ih le_rfl)

theorem improved_in_subtree {G G' : WDigraph n} {s u v : Fin n} {par : Fin n → Option (Fin n)}
    (hag : ∀ x y, ¬ (x = u ∧ y = v) → G'.wt x y = G.wt x y) (hT : IsSPT G' s par) {x : Fin n}
    (hx : G'.dist s x < G.dist s x) : par v = some u ∧ x ∈ subtree s par v := by
  obtain ⟨k, hk⟩ := hT.reaches_src x (ne_top_of_lt hx)
  by_contra hcon
  have hav : ∀ j, anc par x j = some v → par v ≠ some u := by
    intro j hj hpv
    exact hcon ⟨hpv, by
      unfold subtree; rw [if_pos (Or.inr (by rw [hpv]; rfl))]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨j, hj⟩⟩
  exact absurd (chain_avoid_dist hag hT k x hk hav) (not_le.2 hx)

theorem noChange_spec {G G' : WDigraph n} {s u v : Fin n} {d : Fin n → ℝ≥0∞}
    {par : Fin n → Option (Fin n)} (hd : ∀ x, d x = G.dist s x) (hT : TreeInv G' s d par)
    (hag : ∀ x y, ¬ (x = u ∧ y = v) → G'.ewt x y = G.ewt x y)
    (huv : d v ≤ d u + G'.ewt u v) :
    (∀ x, d x = G'.dist s x) ∧ IsSPT G' s par := by
  refine hT.final (by rw [hd, dist_self]) ?_
  intro x y _
  by_cases hxy : x = u ∧ y = v
  · obtain ⟨rfl, rfl⟩ := hxy; exact huv
  · rw [hag x y hxy, hd, hd]; exact dist_triangle G s x y

theorem decUpdate_spec (HS : HeapSpec Good Φ) (ds : DS n) (hI : SInv Good ds) (u v : Fin n)
    (w' : ℝ≥0) (isInsert : Bool) (huv : u ≠ v)
    (hle : ∀ x y, (ds.graph.setArc u v (some w')).ewt x y ≤ ds.graph.ewt x y) :
    (decUpdate ds u v w' isInsert).ds.graph = ds.graph.setArc u v (some w') ∧
    (decUpdate ds u v w' isInsert).ds.src = ds.src ∧ SInv Good (decUpdate ds u v w' isInsert).ds ∧
    (decUpdate ds u v w' isInsert).processed = Finset.univ.filter
      (fun x => (ds.graph.setArc u v (some w')).dist ds.src x < ds.graph.dist ds.src x) ∧
    (decUpdate ds u v w' isInsert).processed.card ≤
      subtreeSize ds.src (decUpdate ds u v w' isInsert).ds.par (u, v) ∧
    (decUpdate ds u v w' isInsert).scanned.card ≤
      subtreeOut (ds.graph.setArc u v (some w')) ds.src (decUpdate ds u v w' isInsert).ds.par (u, v) ∧
    (decUpdate ds u v w' isInsert).cost ≤ 8 + (decUpdate ds u v w' isInsert).processed.card *
      (22 + 20 * Nat.log 2 (decUpdate ds u v w' isInsert).processed.card) +
      12 * (decUpdate ds u v w' isInsert).scanned.card := by
  obtain ⟨G, s, d, par, valid, heap⟩ := ds
  have hd : ∀ x, d x = G.dist s x := hI.exact
  have hT0 : TreeInv G s d par := by
    have := TreeInv.of_spt hI.spt
    have hdf : d = G.dist s := funext hd
    simp only at this; rw [hdf]; exact this
  set G' := G.setArc u v (some w') with hG'
  have hle' : ∀ x y, G'.ewt x y ≤ G.ewt x y := hle
  have hT1 : TreeInv G' s d par := hT0.mono hle'
  have hag : ∀ x y, ¬ (x = u ∧ y = v) → G'.ewt x y = G.ewt x y :=
    fun x y h => setArc_ewt_of_ne G u v _ h
  have hagw : ∀ x y, ¬ (x = u ∧ y = v) → G'.wt x y = G.wt x y :=
    fun x y h => setArc_wt_of_ne G u v _ h
  have hew : G'.ewt u v = (w' : ℝ≥0∞) := setArc_ewt_self_some G w' huv
  have hc0 : (if isInsert then 2 else 1) ≤ 2 := by split <;> omega
  have noch : d v ≤ d u + (w' : ℝ≥0∞) →
      SInv Good (⟨G', s, d, par, valid, heap⟩ : DS n) ∧
      Finset.univ.filter (fun x => G'.dist s x < G.dist s x) = ∅ := by
    intro hv
    obtain ⟨h1, h2⟩ := noChange_spec hd hT1 hag (by rw [hew]; exact hv)
    refine ⟨⟨hI.good, hI.np, h1, h2⟩, ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    rw [← h1, hd]
  by_cases hvs : v = s
  · rw [decUpdate_src _ u v w' isInsert hvs]
    obtain ⟨h1, h2⟩ := noch (by
      have : d v = 0 := by rw [hd, hvs, dist_self]
      rw [this]; exact zero_le)
    refine ⟨rfl, rfl, h1, h2.symm, by simp, by simp, ?_⟩
    simp only [Finset.card_empty]; omega
  by_cases hlt : d u + (w' : ℝ≥0∞) < d v
  swap
  · rw [decUpdate_nolt _ u v w' isInsert hvs hlt]
    obtain ⟨h1, h2⟩ := noch (not_lt.1 hlt)
    refine ⟨rfl, rfl, h1, h2.symm, by simp, by simp, ?_⟩
    simp only [Finset.card_empty]; omega
  rw [decUpdate_lt _ u v w' isInsert hvs hlt]
  simp only
  have hnp := hI.np
  simp only at hnp
  obtain ⟨hG, hP, hK, hC⟩ := HS.ins n heap v (d u + w') hI.good (hnp v)
  have hΦ := (HS.idle n heap hI.good hnp).1
  have hpres : ∀ t, (heap.insert v (d u + w')).1.present t = true → t = v := by
    intro t ht
    rw [hP] at ht
    by_cases htv : t = v
    · exact htv
    · rw [Function.update_of_ne htv, hnp t] at ht; exact absurd ht (by simp)
  have hadj : G'.Adj u v := by rw [adj_iff_ewt_ne_top, hew]; exact ENNReal.coe_ne_top
  have hI0 : LInv Good Φ G' s (Finset.univ.erase s) d {v} {v} ∅ ((if isInsert then 2 else 1) + 5)
      (⟨G', s, Function.update d v (d u + w'), Function.update par v (some u), valid,
        (heap.insert v (d u + w')).1⟩ : DS n)
      ∅ ((if isInsert then 2 else 1) + 2 + (heap.insert v (d u + w')).2) {v} ∅ := by
    refine ⟨rfl, rfl, hG, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩
    · intro t ht
      have := hpres t ht; subst this
      simp only [hK, Function.update_self]
    · intro x y hxy hx
      simp only at hx ⊢
      have hxv : x ≠ v := by
        rintro rfl; rw [hP, Function.update_self] at hx; exact absurd hx (by simp)
      rw [Function.update_of_ne hxv]
      by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self]
        by_cases hxu : x = u
        · subst hxu; rw [hew]
        · have hne : ¬ (x = u ∧ y = y) := fun h => hxu h.1
          rw [hag x y hne]
          refine hlt.le.trans ?_
          rw [hd, hd]; exact dist_triangle G s x y
      · rw [Function.update_of_ne hyv]
        have hne : ¬ (x = u ∧ y = v) := fun h => hyv h.2
        rw [hag x y hne, hd, hd]; exact dist_triangle G s x y
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hy
      subst hy
      simp only
      rw [Function.update_of_ne (Ne.symm hvs), hd, dist_self, dist_self]
    · have := hT1.relax hadj (by rw [hew]; exact hlt) hvs
      rw [hew] at this; exact this
    · intro x hx
      simp only [Finset.mem_singleton] at hx; subst hx
      simp only [Function.update_self]; exact hlt
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      simp only; rw [Function.update_of_ne hx]
    · intro t ht
      have := hpres t ht; subst this; simp
    · intro x hx
      simp only [Finset.mem_singleton] at hx; subst hx; simp
    · ext e; simp [arcsOut]
    · simp only [Finset.card_empty, zero_mul, add_zero, Finset.sum_empty, mul_zero]
      omega
  have hal : ∀ (S' : Finset (Fin n)) (y : Fin n),
      ((if false = true then decide (y ∈ (∅ : Finset (Fin n)) ∧ y ∉ S') else decide (y ≠ s)) = true →
        y ∈ Finset.univ.erase s) ∧
      ((if false = true then decide (y ∈ (∅ : Finset (Fin n)) ∧ y ∉ S') else decide (y ≠ s)) = false →
        y ∉ Finset.univ.erase s ∨ y ∈ S') := by
    intro S' y
    simp only [Bool.false_eq_true, if_false, decide_eq_true_eq, decide_eq_false_iff_not, not_not,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨id, fun h => Or.inl h⟩
  obtain ⟨S', c', hL, hnp', hcost⟩ := loop_spec HS false ∅ (by simp) hal (n + 1) _ ∅ _ {v} ∅ hI0
    (by simp)
  generalize relaxLoop false ∅ (n + 1) _ ∅ _ {v} ∅ = r at hL hnp' hcost ⊢
  have hfin := hL.final hnp' (by simp)
  have hg := hL.graph
  have hs := hL.src
  have hproc : r.processed = Finset.univ.filter (fun x => G'.dist s x < G.dist s x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hfin.1 x, ← hd x]
    constructor
    · exact hL.plt x
    · intro h; by_contra hx; rw [hL.peq x hx] at h; exact lt_irrefl _ h
  have hvP : v ∈ r.processed := by
    rw [hproc]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc G'.dist s v ≤ G'.dist s u + G'.ewt u v := dist_triangle G' s u v
      _ ≤ d u + w' := by rw [hew]; exact add_le_add (hT1.dist_le u) le_rfl
      _ < d v := hlt
      _ = G.dist s v := hd v
  have hPv : r.processed ∪ {v} = r.processed := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (h | rfl); exact h; exact hvP
    · exact Or.inl
  have hSP : S' ⊆ r.processed := by have := hL.SP; rwa [hPv] at this
  have hsc : r.scanned = arcsOut G' S' := by have := hL.scan; rw [this]; simp
  have hspt : IsSPT G' s r.ds.par := hfin.2
  have hsub : r.ds.par v = some u ∧ r.processed ⊆ subtree s r.ds.par v := by
    have hx := hvP
    rw [hproc] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(improved_in_subtree hagw hspt hx).1, fun x hxP => ?_⟩
    rw [hproc] at hxP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxP
    exact (improved_in_subtree hagw hspt hxP).2
  refine ⟨hg, hs, ⟨hL.good, hnp', ?_, ?_⟩, hproc, ?_, ?_, ?_⟩
  · rw [hg, hs]; exact hfin.1
  · rw [hg, hs]; exact hspt
  · unfold subtreeSize; simp only; rw [if_pos hsub.1]; exact Finset.card_le_card hsub.2
  · unfold subtreeOut; simp only; rw [if_pos hsub.1, hsc, card_arcsOut]
    exact Finset.sum_le_sum_of_subset (hSP.trans hsub.2)
  · rw [hcost]
    have h1 := hL.cost
    rw [hPv] at h1
    have h2 : S'.card * (22 + 20 * Nat.log 2 r.processed.card) ≤
        r.processed.card * (22 + 20 * Nat.log 2 r.processed.card) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hSP)
    have h3 : ∑ x ∈ S', G'.outDeg x = r.scanned.card := by rw [hsc, card_arcsOut]
    rw [h3] at h1
    generalize S'.card * (22 + 20 * Nat.log 2 r.processed.card) = X at h1 h2
    omega

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

theorem mem_inList (G : WDigraph n) (x y : Fin n) : x ∈ G.inList y ↔ G.Adj x y := by
  simp [WDigraph.inList, List.mem_filter, List.mem_finRange]

theorem inList_length (G : WDigraph n) (y : Fin n) : (G.inList y).length = G.inDeg y := by
  have hnd : (G.inList y).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold WDigraph.inDeg
  congr 1
  ext x; simp [mem_inList]

def arcsIn (G : WDigraph n) (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.2 ∈ A ∧ G.Adj e.1 e.2

theorem card_arcsIn (G : WDigraph n) (A : Finset (Fin n)) :
    (arcsIn G A).card = ∑ y ∈ A, G.inDeg y := by
  have : arcsIn G A = ((Finset.univ : Finset (Fin n)) ×ˢ A).filter fun e => G.Adj e.1 e.2 := by
    ext ⟨a, b⟩; simp [arcsIn]
  rw [this, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold WDigraph.inDeg
  rw [Finset.card_filter]

theorem boundaryScan_pos (A : Finset (Fin n)) (y : Fin n) (ds : DS n) (c : ℕ)
    (E : Finset (Fin n × Fin n)) (x : Fin n) (hc : x ∉ A ∧ ds.d x + ds.graph.ewt x y < ds.d y) :
    boundaryScan A y (ds, c, E) x = (⟨ds.graph, ds.src, Function.update ds.d y (ds.d x + ds.graph.ewt x y),
      Function.update ds.par y (some x), ds.valid, ds.heap⟩, c + 2, insert (x, y) E) := by
  unfold boundaryScan; rw [if_pos hc]

theorem boundaryScan_neg (A : Finset (Fin n)) (y : Fin n) (ds : DS n) (c : ℕ)
    (E : Finset (Fin n × Fin n)) (x : Fin n) (hc : ¬ (x ∉ A ∧ ds.d x + ds.graph.ewt x y < ds.d y)) :
    boundaryScan A y (ds, c, E) x = (ds, c + 1, insert (x, y) E) := by
  unfold boundaryScan; rw [if_neg hc]

structure BInv (G' : WDigraph n) (s : Fin n) (A : Finset (Fin n)) (h0 : FibHeap n)
    (acc : DS n × ℕ × Finset (Fin n × Fin n)) : Prop where
  graph : acc.1.graph = G'
  src : acc.1.src = s
  heap : acc.1.heap = h0
  frozen : ∀ t, t ∉ A → acc.1.d t = G'.dist s t
  tree : TreeInv G' s acc.1.d acc.1.par
  bfeas : ∀ x y, (x, y) ∈ acc.2.2 → x ∉ A → y ∈ A → acc.1.d y ≤ acc.1.d x + G'.ewt x y

theorem BInv.step {G' : WDigraph n} {s : Fin n} {A : Finset (Fin n)} {h0 : FibHeap n}
    {acc : DS n × ℕ × Finset (Fin n × Fin n)} (hI : BInv G' s A h0 acc) (hsA : s ∉ A)
    {x y : Fin n} (hyA : y ∈ A) (hxy : G'.Adj x y) :
    BInv G' s A h0 (boundaryScan A y acc x) ∧ (boundaryScan A y acc x).2.1 ≤ acc.2.1 + 2 ∧
      (boundaryScan A y acc x).2.2 = insert (x, y) acc.2.2 := by
  obtain ⟨⟨Gd, sd, d, par, valid, heap⟩, c, E⟩ := acc
  obtain rfl : Gd = G' := hI.graph
  obtain rfl : sd = s := hI.src
  have hbf := hI.bfeas
  simp only at hbf
  by_cases hc : x ∉ A ∧ d x + Gd.ewt x y < d y
  · rw [boundaryScan_pos A y _ c E x hc]
    refine ⟨⟨rfl, rfl, hI.heap, ?_, ?_, ?_⟩, by simp, rfl⟩
    · intro t ht
      simp only
      rw [Function.update_of_ne (by rintro rfl; exact ht hyA)]; exact hI.frozen t ht
    · exact hI.tree.relax hxy hc.2 (by rintro rfl; exact hsA hyA)
    · intro a b hab ha hb
      simp only at hab ⊢
      have hay : a ≠ y := by rintro rfl; exact ha hyA
      rw [Function.update_of_ne hay]
      rcases Finset.mem_insert.1 hab with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [Function.update_self]
      · by_cases hby : b = y
        · subst hby; rw [Function.update_self]
          exact hc.2.le.trans (hbf a b h ha hb)
        · rw [Function.update_of_ne hby]; exact hbf a b h ha hb
  · rw [boundaryScan_neg A y _ c E x hc]
    refine ⟨⟨rfl, rfl, hI.heap, hI.frozen, hI.tree, ?_⟩, by simp, rfl⟩
    intro a b hab ha hb
    simp only at hab ⊢
    rcases Finset.mem_insert.1 hab with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact not_lt.1 (fun h' => hc ⟨ha, h'⟩)
    · exact hbf a b h ha hb

theorem BInv.inner {G' : WDigraph n} {s : Fin n} {A : Finset (Fin n)} {h0 : FibHeap n}
    (hsA : s ∉ A) {y : Fin n} (hyA : y ∈ A) :
    ∀ (L : List (Fin n)) (acc : DS n × ℕ × Finset (Fin n × Fin n)),
      (∀ x ∈ L, G'.Adj x y) → BInv G' s A h0 acc →
      BInv G' s A h0 (L.foldl (boundaryScan A y) acc) ∧
      (L.foldl (boundaryScan A y) acc).2.1 ≤ acc.2.1 + 2 * L.length ∧
      (L.foldl (boundaryScan A y) acc).2.2 = acc.2.2 ∪ (L.map (fun x => (x, y))).toFinset := by
  intro L
  induction L with
  | nil => intro acc _ hI; simp [hI]
  | cons x L ih =>
    intro acc hL hI
    obtain ⟨h1, h2, h3⟩ := hI.step hsA hyA (hL x (by simp))
    obtain ⟨k1, k2, k3⟩ := ih _ (fun t ht => hL t (by simp [ht])) h1
    refine ⟨k1, ?_, ?_⟩
    · simp only [List.foldl_cons, List.length_cons] at k2 ⊢; omega
    · simp only [List.foldl_cons] at k3 ⊢
      rw [k3, h3]
      ext e; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
        List.mem_cons]
      tauto

theorem BInv.outer {G' : WDigraph n} {s : Fin n} {A : Finset (Fin n)} {h0 : FibHeap n}
    (hsA : s ∉ A) :
    ∀ (Ys : List (Fin n)) (acc : DS n × ℕ × Finset (Fin n × Fin n)),
      (∀ y ∈ Ys, y ∈ A) → BInv G' s A h0 acc →
      BInv G' s A h0 (Ys.foldl (fun acc y => (G'.inList y).foldl (boundaryScan A y) acc) acc) ∧
      (Ys.foldl (fun acc y => (G'.inList y).foldl (boundaryScan A y) acc) acc).2.1 ≤
        acc.2.1 + 2 * (Ys.map (fun y => G'.inDeg y)).sum ∧
      (Ys.foldl (fun acc y => (G'.inList y).foldl (boundaryScan A y) acc) acc).2.2 =
        acc.2.2 ∪ (Finset.univ.filter fun e : Fin n × Fin n => e.2 ∈ Ys ∧ G'.Adj e.1 e.2) := by
  intro Ys
  induction Ys with
  | nil => intro acc _ hI; refine ⟨hI, by simp, ?_⟩; ext e; simp
  | cons y Ys ih =>
    intro acc hY hI
    have hyA : y ∈ A := hY y (by simp)
    obtain ⟨h1, h2, h3⟩ := BInv.inner (h0 := h0) hsA hyA (G'.inList y) acc
      (fun x hx => (mem_inList G' x y).1 hx) hI
    obtain ⟨k1, k2, k3⟩ := ih _ (fun t ht => hY t (by simp [ht])) h1
    refine ⟨k1, ?_, ?_⟩
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons] at k2 ⊢
      rw [inList_length] at h2
      nlinarith
    · simp only [List.foldl_cons] at k3 ⊢
      rw [k3, h3]
      ext ⟨a, b⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_cons, mem_inList, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨x, hx, rfl, rfl⟩) | ⟨hb, hab⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, hx⟩
        · exact Or.inr ⟨Or.inr hb, hab⟩
      · rintro (h | ⟨rfl | hb, hab⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨a, hab, rfl, rfl⟩)
        · exact Or.inr ⟨hb, hab⟩

theorem ins_fold (HS : HeapSpec Good Φ) (dB : Fin n → ℝ≥0∞) :
    ∀ (L Lp : List (Fin n)) (acc : FibHeap n × ℕ), (Lp ++ L).Nodup →
      Good n acc.1 → (∀ t, acc.1.present t = decide (t ∈ Lp ∧ dB t < ⊤)) →
      (∀ t, acc.1.present t = true → acc.1.key t = dB t) →
      acc.2 + Φ n acc.1 ≤ 4 * Lp.length →
      let r := L.foldl (fun (acc : FibHeap n × ℕ) y =>
        if dB y < ⊤ then
          (((acc.1.insert y (dB y)).1, acc.2 + 1 + (acc.1.insert y (dB y)).2) : FibHeap n × ℕ)
        else (acc.1, acc.2 + 1)) acc
      Good n r.1 ∧ (∀ t, r.1.present t = decide (t ∈ Lp ++ L ∧ dB t < ⊤)) ∧
      (∀ t, r.1.present t = true → r.1.key t = dB t) ∧ r.2 + Φ n r.1 ≤ 4 * (Lp ++ L).length := by
  intro L
  induction L with
  | nil =>
    intro Lp acc _ h1 h2 h3 h4
    simp only [List.foldl_nil, List.append_nil]
    exact ⟨h1, h2, h3, h4⟩
  | cons y L ih =>
    intro Lp acc hnd h1 h2 h3 h4
    have hyL : y ∉ Lp := by
      intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 y h y (by simp) rfl
    have hnd' : (Lp ++ [y] ++ L).Nodup := by simpa using hnd
    simp only [List.foldl_cons]
    have key := ih (Lp ++ [y])
    simp only [List.append_assoc, List.singleton_append] at key
    by_cases hy : dB y < ⊤
    · rw [if_pos hy]
      have hpy : acc.1.present y = false := by rw [h2 y]; simp [hyL]
      obtain ⟨g1, g2, g3, g4⟩ := HS.ins n acc.1 y (dB y) h1 hpy
      refine key _ (by simpa using hnd') g1 ?_ ?_ ?_
      · intro t; simp only [g2]
        by_cases hty : t = y
        · subst hty; simp [hy]
        · rw [Function.update_of_ne hty, h2 t]; simp [hty]
      · intro t ht; simp only [g2, g3] at ht ⊢
        by_cases hty : t = y
        · subst hty; simp
        · rw [Function.update_of_ne hty] at ht ⊢; exact h3 t ht
      · simp only [List.length_append, List.length_singleton]; omega
    · rw [if_neg hy]
      refine key _ (by simpa using hnd') h1 ?_ h3 ?_
      · intro t; rw [h2 t]
        by_cases hty : t = y
        · subst hty; simp [hy]
        · simp [hty]
      · simp only [List.length_append, List.length_singleton]; omega

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

noncomputable def incAl (A : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun y => decide (y ∈ A)

noncomputable def incDs1 (ds : DS n) (u v : Fin n) (o' : Option ℝ≥0) (A : Finset (Fin n)) : DS n :=
  ⟨ds.graph.setArc u v o', ds.src, fun y => if y ∈ A then ⊤ else ds.d y,
    fun y => if y ∈ A then none else ds.par y, fun y => if y ∈ A then false else ds.valid y, ds.heap⟩

noncomputable def incBnd (G' : WDigraph n) (A : Finset (Fin n)) (ds1 : DS n) :
    DS n × ℕ × Finset (Fin n × Fin n) :=
  (incAl A).foldl (fun acc y => (G'.inList y).foldl (boundaryScan A y) acc) (ds1, 0, ∅)

noncomputable def incIns (A : Finset (Fin n)) (dB : Fin n → ℝ≥0∞) (h : FibHeap n) : FibHeap n × ℕ :=
  (incAl A).foldl (fun (acc : FibHeap n × ℕ) y =>
        if dB y < ⊤ then
          (((acc.1.insert y (dB y)).1, acc.2 + 1 + (acc.1.insert y (dB y)).2) : FibHeap n × ℕ)
        else (acc.1, acc.2 + 1)) (h, 0)

theorem incUpdate_notree (ds : DS n) (u v : Fin n) (o' : Option ℝ≥0) (h : ds.par v ≠ some u) :
    incUpdate ds u v o' = ⟨⟨ds.graph.setArc u v o', ds.src, ds.d, ds.par, ds.valid, ds.heap⟩,
      1 + (if o'.isNone then 2 else 1), ∅, ∅⟩ := by
  unfold incUpdate; rw [if_pos h]

theorem incUpdate_tree (ds : DS n) (u v : Fin n) (o' : Option ℝ≥0) (h : ds.par v = some u) :
    incUpdate ds u v o' =
      ⟨(relaxLoop true (subtree ds.src ds.par v) (n + 1)
        ⟨(incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.graph,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.src,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.par,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.valid,
         (incIns (subtree ds.src ds.par v) (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d
            (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.heap).1⟩ ∅
        (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
            (if o'.isNone then 2 else 1) + (subtree ds.src ds.par v).card +
          (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).2.1 +
          (incIns (subtree ds.src ds.par v) (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d
            (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.heap).2) ∅
        (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).2.2).ds,
       (relaxLoop true (subtree ds.src ds.par v) (n + 1)
        ⟨(incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.graph,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.src,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.par,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.valid,
         (incIns (subtree ds.src ds.par v) (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d
            (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.heap).1⟩ ∅
        (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
            (if o'.isNone then 2 else 1) + (subtree ds.src ds.par v).card +
          (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).2.1 +
          (incIns (subtree ds.src ds.par v) (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d
            (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.heap).2) ∅
        (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).2.2).cost + (subtree ds.src ds.par v).card,
       subtree ds.src ds.par v,
       (relaxLoop true (subtree ds.src ds.par v) (n + 1)
        ⟨(incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.graph,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.src,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.par,
         (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.valid,
         (incIns (subtree ds.src ds.par v) (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d
            (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.heap).1⟩ ∅
        (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
            (if o'.isNone then 2 else 1) + (subtree ds.src ds.par v).card +
          (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).2.1 +
          (incIns (subtree ds.src ds.par v) (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.d
            (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).1.heap).2) ∅
        (incBnd (ds.graph.setArc u v o') (subtree ds.src ds.par v)
            (incDs1 ds u v o' (subtree ds.src ds.par v))).2.2).scanned⟩ := by
  unfold incUpdate; rw [if_neg (by simpa using h)]; rfl

theorem incAl_nodup (A : Finset (Fin n)) : (incAl A).Nodup := (List.nodup_finRange n).filter _

theorem mem_incAl (A : Finset (Fin n)) (y : Fin n) : y ∈ incAl A ↔ y ∈ A := by
  simp [incAl, List.mem_filter, List.mem_finRange]

theorem incAl_toFinset (A : Finset (Fin n)) : (incAl A).toFinset = A := by
  ext y; simp [mem_incAl]

theorem incAl_length (A : Finset (Fin n)) : (incAl A).length = A.card := by
  rw [← List.toFinset_card_of_nodup (incAl_nodup A), incAl_toFinset]

theorem incAl_sum (A : Finset (Fin n)) (f : Fin n → ℕ) : ((incAl A).map f).sum = ∑ y ∈ A, f y := by
  rw [← List.sum_toFinset f (incAl_nodup A), incAl_toFinset]

theorem mem_subtree_iff {s v u : Fin n} {par : Fin n → Option (Fin n)} (hpv : par v = some u)
    (x : Fin n) : x ∈ subtree s par v ↔ ∃ k, anc par x k = some v := by
  unfold subtree
  rw [if_pos (Or.inr (by rw [hpv]; rfl))]
  simp

theorem incUpdate_spec (HS : HeapSpec Good Φ) (ds : DS n) (hI : SInv Good ds) (u v : Fin n)
    (o' : Option ℝ≥0) (hle : ∀ x y, ds.graph.ewt x y ≤ (ds.graph.setArc u v o').ewt x y) :
    (incUpdate ds u v o').ds.graph = ds.graph.setArc u v o' ∧
    (incUpdate ds u v o').ds.src = ds.src ∧ SInv Good (incUpdate ds u v o').ds ∧
    (incUpdate ds u v o').processed.card ≤ subtreeSize ds.src ds.par (u, v) ∧
    (incUpdate ds u v o').scanned.card ≤
      subtreeOut ds.graph ds.src ds.par (u, v) + subtreeIn ds.graph ds.src ds.par (u, v) ∧
    (incUpdate ds u v o').cost ≤ 8 + (incUpdate ds u v o').processed.card *
      (30 + 20 * Nat.log 2 (incUpdate ds u v o').processed.card) +
      14 * (incUpdate ds u v o').scanned.card := by
  obtain ⟨G, s, d, par, valid, heap⟩ := ds
  have hd : ∀ x, d x = G.dist s x := hI.exact
  have hT0 : TreeInv G s d par := by
    have := TreeInv.of_spt hI.spt
    have hdf : d = G.dist s := funext hd
    simp only at this; rw [hdf]; exact this
  set G' := G.setArc u v o' with hG'
  have hle' : ∀ x y, G.ewt x y ≤ G'.ewt x y := hle
  have hadj' : ∀ x y, G'.Adj x y → G.Adj x y := by
    intro x y h; rw [adj_iff_ewt_ne_top] at h ⊢; exact ne_top_of_le_ne_top h (hle' x y)
  have hdistle : ∀ x, G.dist s x ≤ G'.dist s x :=
    potential_le_dist G' (G.dist s) s (dist_self G s)
      (fun x y _ => (dist_triangle G s x y).trans (add_le_add le_rfl (hle' x y)))
  have hnp := hI.np
  simp only at hnp
  have hΦ := (HS.idle n heap hI.good hnp).1
  by_cases hpv : par v = some u
  swap
  · rw [incUpdate_notree _ u v o' hpv]
    have hT1 : TreeInv G' s d par := by
      refine ⟨hT0.src, hT0.none_imp, hT0.top_imp, ?_, hT0.reach⟩
      intro x y hxy
      have hne : ¬ (y = u ∧ x = v) := by rintro ⟨rfl, rfl⟩; exact hpv hxy
      rw [setArc_adj_of_ne G u v o' hne, setArc_ewt_of_ne G u v o' hne]
      exact hT0.arc x y hxy
    obtain ⟨h1, h2⟩ := hT1.final (by rw [hd, dist_self]) (fun x y _ => by
      rw [hd, hd]; exact (dist_triangle G s x y).trans (add_le_add le_rfl (hle' x y)))
    refine ⟨rfl, rfl, ⟨hI.good, hI.np, h1, h2⟩, by simp, by simp, ?_⟩
    simp only [Finset.card_empty]
    split <;> omega
  rw [incUpdate_tree _ u v o' (by simpa using hpv)]
  simp only
  set A := subtree s par v with hA
  have hmemA := mem_subtree_iff (s := s) hpv
  have hvA : v ∈ A := (hmemA v).2 ⟨0, rfl⟩
  have hsA : s ∉ A := by
    intro h
    obtain ⟨k, hk⟩ := (hmemA s).1 h
    cases k with
    | zero =>
      have : s = v := Option.some.inj hk
      rw [← this, hT0.src] at hpv; exact absurd hpv (by simp)
    | succ k => rw [anc_succ', hT0.src] at hk; simp at hk
  have hchild : ∀ x y, par x = some y → y ∈ A → x ∈ A := by
    intro x y hxy hy
    obtain ⟨k, hk⟩ := (hmemA y).1 hy
    exact (hmemA x).2 ⟨k + 1, by rw [anc_succ', hxy]; exact hk⟩
  have havoid : ∀ x, x ∉ A → ∀ j t, anc par x j = some t → t ∉ A := by
    intro x hx j t ht htA
    obtain ⟨k, hk⟩ := (hmemA t).1 htA
    exact hx ((hmemA x).2 ⟨j + k, by rw [anc_add, ht]; exact hk⟩)
  have hT1 : TreeInv G' s (fun y => if y ∈ A then ⊤ else d y)
      (fun y => if y ∈ A then none else par y) := by
    refine ⟨by simp only [if_neg hsA]; exact hT0.src, ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxA : x ∈ A
      · right; simp [hxA]
      · simp only [if_neg hxA] at hx ⊢; exact hT0.none_imp x hx
    · intro x hx
      by_cases hxA : x ∈ A
      · simp [hxA]
      · simp only [if_neg hxA] at hx ⊢; exact hT0.top_imp x hx
    · intro x y hxy
      by_cases hxA : x ∈ A
      · simp [hxA] at hxy
      · simp only [if_neg hxA] at hxy
        have hyA : y ∉ A := fun h => hxA (hchild x y hxy h)
        have hne : ¬ (y = u ∧ x = v) := by rintro ⟨rfl, rfl⟩; exact hxA hvA
        simp only [if_neg hxA, if_neg hyA]
        rw [setArc_adj_of_ne G u v o' hne, setArc_ewt_of_ne G u v o' hne]
        exact hT0.arc x y hxy
    · intro x hx
      by_cases hxA : x ∈ A
      · simp [hxA] at hx
      · simp only [if_neg hxA] at hx
        obtain ⟨k, hk⟩ := hT0.reach x hx
        refine ⟨k, ?_⟩
        rw [anc_congr par _ x k (fun j _ t ht => by simp [havoid x hxA j t ht])]
        exact hk
  have hfrz : ∀ t, t ∉ A → (fun y => if y ∈ A then ⊤ else d y) t = G'.dist s t := by
    intro t ht
    simp only [if_neg ht]
    refine le_antisymm ?_ ?_
    · rw [hd]; exact hdistle t
    · have := hT1.dist_le t; simpa [ht] using this
  have hB0 : BInv G' s A heap (incDs1 ⟨G, s, d, par, valid, heap⟩ u v o' A, 0, ∅) :=
    ⟨rfl, rfl, rfl, hfrz, hT1, by simp⟩
  obtain ⟨hB, hBc, hBE⟩ := BInv.outer hsA (incAl A) _ (fun y hy => (mem_incAl A y).1 hy) hB0
  have hBE' : (incBnd G' A (incDs1 ⟨G, s, d, par, valid, heap⟩ u v o' A)).2.2 = arcsIn G' A := by
    have := hBE; simp only [Finset.empty_union] at this
    unfold incBnd; rw [this]; ext e; simp [arcsIn, mem_incAl]
  have hBc' : (incBnd G' A (incDs1 ⟨G, s, d, par, valid, heap⟩ u v o' A)).2.1 ≤
      2 * (arcsIn G' A).card := by
    have := hBc; simp only [zero_add, incAl_sum] at this
    rw [card_arcsIn]; exact this
  have hB' : BInv G' s A heap (incBnd G' A (incDs1 ⟨G, s, d, par, valid, heap⟩ u v o' A)) := hB
  clear hB hBc hBE
  generalize incBnd G' A (incDs1 ⟨G, s, d, par, valid, heap⟩ u v o' A) = bnd at hB' hBE' hBc' ⊢
  obtain ⟨⟨Gb, sb, dB, parB, validB, heapB⟩, cB, EB⟩ := bnd
  obtain rfl : Gb = G' := hB'.graph
  have esb : s = sb := hB'.src.symm
  subst esb
  obtain rfl : heapB = heap := hB'.heap
  simp only at hBE' hBc' ⊢
  subst hBE'
  have hins := ins_fold HS dB (incAl A) [] (heapB, 0) (by simpa using incAl_nodup A) hI.good
    (fun t => by simp [hnp t]) (fun t ht => by simp [hnp t] at ht) (by simp [hΦ])
  simp only [List.nil_append, incAl_length] at hins
  obtain ⟨i1, i2, i3, i4⟩ := hins
  have i1' : Good n (incIns A dB heapB).1 := i1
  have i2' : ∀ t, (incIns A dB heapB).1.present t = decide (t ∈ incAl A ∧ dB t < ⊤) := i2
  have i3' : ∀ t, (incIns A dB heapB).1.present t = true → (incIns A dB heapB).1.key t = dB t := i3
  have i4' : (incIns A dB heapB).2 + Φ n (incIns A dB heapB).1 ≤ 4 * A.card := i4
  clear i1 i2 i3 i4
  generalize incIns A dB heapB = ins at i1' i2' i3' i4' ⊢
  obtain ⟨hins, cI⟩ := ins
  simp only at i1' i2' i3' i4' ⊢
  have hbf := hB'.bfeas
  have hfr := hB'.frozen
  have htr := hB'.tree
  simp only at hbf hfr htr
  set C₀ := 1 + A.card + A.card + (if o'.isNone then 2 else 1) + A.card + cB + 4 * A.card with hC₀
  have hI0 : LInv Good Φ G' s A dB A ∅ (arcsIn G' A) C₀
      (⟨G', s, dB, parB, validB, hins⟩ : DS n) ∅
      (1 + A.card + A.card + (if o'.isNone then 2 else 1) + A.card + cB + cI) ∅ (arcsIn G' A) := by
    refine ⟨rfl, rfl, i1', i3', by simp, by simp, ?_, hfr, htr, by simp, fun _ _ => rfl, ?_,
      by simp, by simp, by simp [arcsOut], ?_⟩
    · intro x y hxy hx
      simp only at hx ⊢
      rw [i2' x] at hx
      simp only [decide_eq_false_iff_not, not_and, mem_incAl] at hx
      by_cases hxA : x ∈ A
      · have : dB x = ⊤ := not_lt_top_iff.1 (hx hxA)
        rw [this, top_add]; exact le_top
      · by_cases hyA : y ∈ A
        · exact hbf x y (by simp [arcsIn, hyA, hxy]) hxA hyA
        · rw [hfr x hxA, hfr y hyA]; exact dist_triangle G' s x y
    · intro t ht
      rw [i2' t] at ht
      simp only [decide_eq_true_eq, mem_incAl] at ht
      simp [ht.1]
    · simp only [Finset.card_empty, zero_mul, add_zero, Finset.sum_empty, mul_zero]
      omega
  have hal : ∀ (S' : Finset (Fin n)) (y : Fin n),
      ((if true = true then decide (y ∈ A ∧ y ∉ S') else decide (y ≠ s)) = true → y ∈ A) ∧
      ((if true = true then decide (y ∈ A ∧ y ∉ S') else decide (y ≠ s)) = false →
        y ∉ A ∨ y ∈ S') := by
    intro S' y
    simp only [if_true, decide_eq_true_eq, decide_eq_false_iff_not, not_and, not_not]
    exact ⟨fun h => h.1, fun h => by by_cases hy : y ∈ A; exact Or.inr (h hy); exact Or.inl hy⟩
  obtain ⟨S', c', hL, hnp', hcost⟩ := loop_spec HS true A hsA hal (n + 1) _ ∅ _ ∅ _ hI0 (by simp)
  generalize relaxLoop true A (n + 1) _ ∅ _ ∅ _ = r at hL hnp' hcost ⊢
  have hfin := hL.final hnp' hsA
  have hPA : r.processed ∪ A = A := by
    have := hL.PT
    ext x; simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · have := this h; simpa using this
      · exact h
    · exact Or.inr
  have hSA : S' ⊆ A := by have := hL.SP; rwa [hPA] at this
  have hsc : r.scanned = arcsIn G' A ∪ arcsOut G' S' := hL.scan
  have hcardA : A.card = (subtree s par v).card := rfl
  refine ⟨hL.graph, hL.src, ⟨hL.good, hnp', ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hL.graph, hL.src]; exact hfin.1
  · rw [hL.graph, hL.src]; exact hfin.2
  · unfold subtreeSize; simp only; rw [if_pos hpv]
  · unfold subtreeOut subtreeIn; simp only; rw [if_pos hpv, if_pos hpv, hsc]
    refine (Finset.card_union_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [card_arcsOut]
      refine (Finset.sum_le_sum_of_subset hSA).trans ?_
      refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hadj' x y hy
    · rw [card_arcsIn]
      refine Finset.sum_le_sum fun y _ => Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hadj' x y hx
  · rw [hcost]
    have h1 := hL.cost
    rw [hPA] at h1
    have h2 : S'.card * (22 + 20 * Nat.log 2 A.card) ≤ A.card * (22 + 20 * Nat.log 2 A.card) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hSA)
    have h3 : ∑ x ∈ S', G'.outDeg x ≤ r.scanned.card := by
      rw [← card_arcsOut, hsc]; exact Finset.card_le_card Finset.subset_union_right
    have h4 : (arcsIn G' A).card ≤ r.scanned.card := by
      rw [hsc]; exact Finset.card_le_card Finset.subset_union_left
    have h5 : (if o'.isNone then 2 else 1) ≤ 2 := by split <;> omega
    have e1 : A.card * (30 + 20 * Nat.log 2 A.card) =
        A.card * (22 + 20 * Nat.log 2 A.card) + 8 * A.card := by ring
    rw [e1]
    generalize S'.card * (22 + 20 * Nat.log 2 A.card) = X at h1 h2
    generalize A.card * (22 + 20 * Nat.log 2 A.card) = Y at h2 ⊢
    omega

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

theorem setArc_wt_of_not {n : ℕ} (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0) {x y : Fin n}
    (h : ¬ (x = u ∧ y = v ∧ u ≠ v)) : (G.setArc u v o).ewt x y = G.ewt x y := by
  have : (G.setArc u v o).wt x y = G.wt x y := by
    show (if x = u ∧ y = v ∧ u ≠ v then o else G.wt x y) = G.wt x y
    rw [if_neg h]
  unfold WDigraph.ewt; rw [this]

theorem setArc_ewt_le {n : ℕ} (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0)
    (h : u ≠ v → (G.setArc u v o).ewt u v ≤ G.ewt u v) :
    ∀ x y, (G.setArc u v o).ewt x y ≤ G.ewt x y := by
  intro x y
  by_cases hxy : x = u ∧ y = v ∧ u ≠ v
  · obtain ⟨rfl, rfl, huv⟩ := hxy; exact h huv
  · rw [setArc_wt_of_not G u v o hxy]

theorem setArc_ewt_ge {n : ℕ} (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0)
    (h : u ≠ v → G.ewt u v ≤ (G.setArc u v o).ewt u v) :
    ∀ x y, G.ewt x y ≤ (G.setArc u v o).ewt x y := by
  intro x y
  by_cases hxy : x = u ∧ y = v ∧ u ≠ v
  · obtain ⟨rfl, rfl, huv⟩ := hxy; exact h huv
  · rw [setArc_wt_of_not G u v o hxy]

theorem wt_some_ne {n : ℕ} (G : WDigraph n) {u v : Fin n} {w : ℝ≥0} (h : G.wt u v = some w) :
    u ≠ v := adj_ne G (adj_of_wt G h)

theorem applyUpdate_spec (HS : HeapSpec Good Φ) {n : ℕ} (ds : DS n) (hI : SInv Good ds)
    (upd : Update n) : SInv Good (applyUpdate ds upd).ds ∧ (applyUpdate ds upd).ds.src = ds.src := by
  cases upd with
  | insert u v w =>
    by_cases hc : u ≠ v ∧ ds.graph.wt u v = none
    · have e : applyUpdate ds (.insert u v w) = decUpdate ds u v w true := by
        simp only [applyUpdate]; rw [if_pos hc]
      rw [e]
      obtain ⟨-, h2, h3, -⟩ := decUpdate_spec HS ds hI u v w true hc.1
        (setArc_ewt_le _ u v _ (fun huv => by
          have : ds.graph.ewt u v = ⊤ := by unfold WDigraph.ewt; rw [hc.2]
          rw [this]; exact le_top))
      exact ⟨h3, h2⟩
    · have e : applyUpdate ds (.insert u v w) = ⟨ds, 1, ∅, ∅⟩ := by
        simp only [applyUpdate]; rw [if_neg hc]
      rw [e]; exact ⟨hI, rfl⟩
  | delete u v =>
    by_cases hc : (ds.graph.wt u v).isSome
    · have e : applyUpdate ds (.delete u v) = incUpdate ds u v none := by
        simp only [applyUpdate]; rw [if_pos hc]
      rw [e]
      obtain ⟨-, h2, h3, -⟩ := incUpdate_spec HS ds hI u v none
        (setArc_ewt_ge _ u v _ (fun huv => by
          have : (ds.graph.setArc u v none).ewt u v = ⊤ := by
            unfold WDigraph.ewt; rw [setArc_wt_self _ _ huv]
          rw [this]; exact le_top))
      exact ⟨h3, h2⟩
    · have e : applyUpdate ds (.delete u v) = ⟨ds, 1, ∅, ∅⟩ := by
        simp only [applyUpdate]; rw [if_neg hc]
      rw [e]; exact ⟨hI, rfl⟩
  | reweight u v w =>
    cases hw : ds.graph.wt u v with
    | none =>
      have e : applyUpdate ds (.reweight u v w) = ⟨ds, 1, ∅, ∅⟩ := by
        simp only [applyUpdate]; rw [hw]
      rw [e]; exact ⟨hI, rfl⟩
    | some w0 =>
      have huv := wt_some_ne _ hw
      by_cases hle : w ≤ w0
      · have e : applyUpdate ds (.reweight u v w) = decUpdate ds u v w false := by
          simp only [applyUpdate]; rw [hw]; simp only; rw [if_pos hle]
        rw [e]
        obtain ⟨-, h2, h3, -⟩ := decUpdate_spec HS ds hI u v w false huv
          (setArc_ewt_le _ u v _ (fun huv => by
            rw [setArc_ewt_self_some _ _ huv, ewt_of_wt _ hw]; exact_mod_cast hle))
        exact ⟨h3, h2⟩
      · have e : applyUpdate ds (.reweight u v w) = incUpdate ds u v (some w) := by
          simp only [applyUpdate]; rw [hw]; simp only; rw [if_neg hle]
        rw [e]
        obtain ⟨-, h2, h3, -⟩ := incUpdate_spec HS ds hI u v (some w)
          (setArc_ewt_ge _ u v _ (fun huv => by
            rw [setArc_ewt_self_some _ _ huv, ewt_of_wt _ hw]; exact_mod_cast (not_le.1 hle).le))
        exact ⟨h3, h2⟩

theorem initDS_SInv (HS : HeapSpec Good Φ) {n : ℕ} (G : WDigraph n) (s : Fin n) :
    SInv Good (initDS G s).ds ∧ (initDS G s).ds.src = s ∧ (initDS G s).ds.graph = G := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := initDS_spec HS G s
  refine ⟨⟨h3, h4, ?_, ?_⟩, h2, h1⟩
  · rw [h1, h2]; exact h5
  · rw [h1, h2]; exact h6

theorem runUpdates_SInv (HS : HeapSpec Good Φ) {n : ℕ} :
    ∀ (us : List (Update n)) (ds : DS n), SInv Good ds →
      SInv Good (runUpdates ds us) ∧ (runUpdates ds us).src = ds.src
  | [], ds, h => ⟨h, rfl⟩
  | u :: us, ds, h => by
    obtain ⟨h1, h2⟩ := applyUpdate_spec HS ds h u
    obtain ⟨k1, k2⟩ := runUpdates_SInv HS us _ h1
    exact ⟨k1, k2.trans h2⟩

theorem reachable_SInv (HS : HeapSpec Good Φ) {n : ℕ} {G : WDigraph n} {s : Fin n} {ds : DS n}
    (h : IsReachableState G s ds) : SInv Good ds ∧ ds.src = s ∧ ds.graph = G := by
  obtain ⟨G₀, us, rfl, hG⟩ := h
  obtain ⟨i1, i2, -⟩ := initDS_SInv HS G₀ s
  obtain ⟨k1, k2⟩ := runUpdates_SInv HS us _ i1
  exact ⟨k1, k2.trans i2, hG⟩

theorem reachable_inv_of (HS : HeapSpec Good Φ) {n : ℕ} (G : WDigraph n) (s : Fin n) (ds : DS n)
    (h : IsReachableState G s ds) :
    ds.src = s ∧ (∀ v, ds.d v = G.dist s v) ∧ IsSPT G s ds.par ∧
      ∀ x, ds.heap.present x = false := by
  obtain ⟨hI, hs, hG⟩ := reachable_SInv HS h
  refine ⟨hs, ?_, ?_, hI.np⟩
  · rw [← hG, ← hs]; exact hI.exact
  · rw [← hG, ← hs]; exact hI.spt


theorem natLog_mul_log_two_le (N : ℕ) (hN : N ≠ 0) :
    (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  exact_mod_cast Nat.pow_log_le_self 2 hN

theorem cost_real_bound (N M c : ℕ) (h : c ≤ 8 + N * (30 + 20 * Nat.log 2 N) + 14 * M) :
    (c : ℝ) ≤ 100 * (1 + (M : ℝ) + (N : ℝ) * Real.log (2 + (N : ℝ))) := by
  have ha := Real.log_two_gt_d9
  have hℓ : Real.log 2 ≤ Real.log (2 + (N : ℝ)) :=
    Real.log_le_log (by norm_num) (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have hL : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (2 + (N : ℝ)) := by
    by_cases hN : N = 0
    · subst hN; simp only [Nat.log_zero_right, Nat.cast_zero, zero_mul, add_zero] at hℓ ⊢; linarith
    · refine (natLog_mul_log_two_le N hN).trans (Real.log_le_log (by positivity) (by linarith))
  have hc : (c : ℝ) ≤ 8 + (N : ℝ) * (30 + 20 * (Nat.log 2 N : ℝ)) + 14 * (M : ℝ) := by
    exact_mod_cast h
  have hL0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have key : 30 + 20 * (Nat.log 2 N : ℝ) ≤ 100 * Real.log (2 + (N : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left ha.le hL0]
  have key2 := mul_le_mul_of_nonneg_left key hN0
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  nlinarith

theorem init_real_bound (n m c : ℕ) (hn : 2 ≤ n) (h : c ≤ 4 + n * (22 + 20 * Nat.log 2 n) + 13 * m + n) :
    (c : ℝ) ≤ 100 * ((m : ℝ) + (n : ℝ) * Real.log n) := by
  have ha := Real.log_two_gt_d9
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hL := natLog_mul_log_two_le n (by omega)
  have hc : (c : ℝ) ≤ 4 + (n : ℝ) * (22 + 20 * (Nat.log 2 n : ℝ)) + 13 * (m : ℝ) + n := by
    exact_mod_cast h
  have hL0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have key : 23 + 20 * (Nat.log 2 n : ℝ) + 2 ≤ 100 * Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left ha.le hL0]
  have key2 := mul_le_mul_of_nonneg_left key hN0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

theorem init_cost_of (HS : HeapSpec Good Φ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : WDigraph n) (s : Fin n),
      ((initDS G s).cost : ℝ) ≤ K * (G.numArcs + n * Real.log n) := by
  refine ⟨100, by norm_num, 2, fun n hn G s => ?_⟩
  obtain ⟨-, -, -, -, -, -, h⟩ := initDS_spec HS G s
  exact init_real_bound n G.numArcs _ hn h

end ExactDynamicSSSP.ExpectedUpdate.EN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate

variable {Good : (n : ℕ) → FibHeap n → Prop} {Φ : (n : ℕ) → FibHeap n → ℕ}

theorem dec_bound_weaken (N M L c : ℕ) (h : c ≤ 8 + N * (22 + 20 * L) + 12 * M) :
    c ≤ 8 + N * (30 + 20 * L) + 14 * M := by
  have := Nat.mul_le_mul_left N (show 22 + 20 * L ≤ 30 + 20 * L by omega)
  omega

theorem trivial_cost_bound {n : ℕ} (ds : DS n) :
    (((⟨ds, 1, ∅, ∅⟩ : Run n).cost : ℕ) : ℝ) ≤
      100 * (1 + (((⟨ds, 1, ∅, ∅⟩ : Run n).scanned.card : ℕ) : ℝ) +
        (((⟨ds, 1, ∅, ∅⟩ : Run n).processed.card : ℕ) : ℝ) *
          Real.log (2 + (((⟨ds, 1, ∅, ∅⟩ : Run n).processed.card : ℕ) : ℝ))) := by
  simp only [Finset.card_empty, Nat.cast_zero, Nat.cast_one, add_zero, zero_mul]
  norm_num

theorem update_engine_of (HS : HeapSpec Good Φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : WDigraph n) (s : Fin n) (ds : DS n),
      IsReachableState G s ds → ∀ upd : Update n,
        ((applyUpdate ds upd).cost : ℝ) ≤
          K * (1 + ((applyUpdate ds upd).scanned.card : ℝ) +
            ((applyUpdate ds upd).processed.card : ℝ) *
              Real.log (2 + ((applyUpdate ds upd).processed.card : ℝ))) ∧
        (((∃ u v w, upd = .insert u v w ∧ u ≠ v ∧ G.wt u v = none) ∨
            (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w ≤ w0)) →
          (applyUpdate ds upd).ds.graph = upd.applyTo G ∧
          (applyUpdate ds upd).processed =
            Finset.univ.filter (fun x => (upd.applyTo G).dist s x < G.dist s x) ∧
          (applyUpdate ds upd).processed.card ≤
            subtreeSize s (applyUpdate ds upd).ds.par upd.arc ∧
          (applyUpdate ds upd).scanned.card ≤
            subtreeOut (upd.applyTo G) s (applyUpdate ds upd).ds.par upd.arc) ∧
        (((∃ u v, upd = .delete u v ∧ (G.wt u v).isSome) ∨
            (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w0 < w)) →
          (applyUpdate ds upd).ds.graph = upd.applyTo G ∧
          (applyUpdate ds upd).processed.card ≤ subtreeSize s ds.par upd.arc ∧
          (applyUpdate ds upd).scanned.card ≤
            subtreeOut G s ds.par upd.arc + subtreeIn G s ds.par upd.arc) := by
  refine ⟨100, by norm_num, fun n G s ds hreach upd => ?_⟩
  obtain ⟨hI, hs, hG⟩ := reachable_SInv HS hreach
  subst hG; subst hs
  cases upd with
  | insert u v w =>
    by_cases hc : u ≠ v ∧ ds.graph.wt u v = none
    · have e : applyUpdate ds (.insert u v w) = decUpdate ds u v w true := by
        simp only [applyUpdate]; rw [if_pos hc]
      rw [e]
      obtain ⟨g1, -, -, p1, p2, p3, c1⟩ := decUpdate_spec HS ds hI u v w true hc.1
        (setArc_ewt_le _ u v _ (fun huv => by
          have : ds.graph.ewt u v = ⊤ := by unfold WDigraph.ewt; rw [hc.2]
          rw [this]; exact le_top))
      refine ⟨cost_real_bound _ _ _ (dec_bound_weaken _ _ _ _ c1), fun _ => ⟨g1, p1, p2, p3⟩, ?_⟩
      rintro (⟨u', v', h, -⟩ | ⟨u', v', w', w0, h, -⟩) <;> cases h
    · have e : applyUpdate ds (.insert u v w) = ⟨ds, 1, ∅, ∅⟩ := by
        simp only [applyUpdate]; rw [if_neg hc]
      rw [e]
      refine ⟨trivial_cost_bound ds, ?_, ?_⟩
      · rintro (⟨u', v', w', h, h1, h2⟩ | ⟨u', v', w', w0, h, -⟩)
        · cases h; exact absurd ⟨h1, h2⟩ hc
        · cases h
      · rintro (⟨u', v', h, -⟩ | ⟨u', v', w', w0, h, -⟩) <;> cases h
  | delete u v =>
    by_cases hc : (ds.graph.wt u v).isSome
    · have e : applyUpdate ds (.delete u v) = incUpdate ds u v none := by
        simp only [applyUpdate]; rw [if_pos hc]
      rw [e]
      obtain ⟨g1, -, -, p1, p2, c1⟩ := incUpdate_spec HS ds hI u v none
        (setArc_ewt_ge _ u v _ (fun huv => by
          have : (ds.graph.setArc u v none).ewt u v = ⊤ := by
            unfold WDigraph.ewt; rw [setArc_wt_self _ _ huv]
          rw [this]; exact le_top))
      refine ⟨cost_real_bound _ _ _ c1, ?_, fun _ => ⟨g1, p1, p2⟩⟩
      rintro (⟨u', v', w', h, -⟩ | ⟨u', v', w', w0, h, -⟩) <;> cases h
    · have e : applyUpdate ds (.delete u v) = ⟨ds, 1, ∅, ∅⟩ := by
        simp only [applyUpdate]; rw [if_neg hc]
      rw [e]
      refine ⟨trivial_cost_bound ds, ?_, ?_⟩
      · rintro (⟨u', v', w', h, -⟩ | ⟨u', v', w', w0, h, -⟩) <;> cases h
      · rintro (⟨u', v', h, h1⟩ | ⟨u', v', w', w0, h, -⟩)
        · cases h; exact absurd h1 hc
        · cases h
  | reweight u v w =>
    cases hw : ds.graph.wt u v with
    | none =>
      have e : applyUpdate ds (.reweight u v w) = ⟨ds, 1, ∅, ∅⟩ := by
        simp only [applyUpdate]; rw [hw]
      rw [e]
      refine ⟨trivial_cost_bound ds, ?_, ?_⟩
      · rintro (⟨u', v', w', h, -⟩ | ⟨u', v', w', w0, h, h1, -⟩)
        · cases h
        · cases h; rw [hw] at h1; cases h1
      · rintro (⟨u', v', h, -⟩ | ⟨u', v', w', w0, h, h1, -⟩)
        · cases h
        · cases h; rw [hw] at h1; cases h1
    | some w0 =>
      have huv := wt_some_ne _ hw
      by_cases hle : w ≤ w0
      · have e : applyUpdate ds (.reweight u v w) = decUpdate ds u v w false := by
          simp only [applyUpdate]; rw [hw]; simp only; rw [if_pos hle]
        rw [e]
        obtain ⟨g1, -, -, p1, p2, p3, c1⟩ := decUpdate_spec HS ds hI u v w false huv
          (setArc_ewt_le _ u v _ (fun huv => by
            rw [setArc_ewt_self_some _ _ huv, ewt_of_wt _ hw]; exact_mod_cast hle))
        refine ⟨cost_real_bound _ _ _ (dec_bound_weaken _ _ _ _ c1), fun _ => ⟨g1, p1, p2, p3⟩, ?_⟩
        rintro (⟨u', v', h, -⟩ | ⟨u', v', w', w1, h, h1, h2⟩)
        · cases h
        · cases h; rw [hw] at h1; cases h1; exact absurd hle (not_le.2 h2)
      · have e : applyUpdate ds (.reweight u v w) = incUpdate ds u v (some w) := by
          simp only [applyUpdate]; rw [hw]; simp only; rw [if_neg hle]
        rw [e]
        obtain ⟨g1, -, -, p1, p2, c1⟩ := incUpdate_spec HS ds hI u v (some w)
          (setArc_ewt_ge _ u v _ (fun huv => by
            rw [setArc_ewt_self_some _ _ huv, ewt_of_wt _ hw]; exact_mod_cast (not_le.1 hle).le))
        refine ⟨cost_real_bound _ _ _ c1, ?_, fun _ => ⟨g1, p1, p2⟩⟩
        rintro (⟨u', v', w', h, -⟩ | ⟨u', v', w', w1, h, h1, h2⟩)
        · cases h
        · cases h; rw [hw] at h1; cases h1; exact absurd h2 hle

end ExactDynamicSSSP.ExpectedUpdate.EN

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : WDigraph n) (s : Fin n) (ds : DS n),
      IsReachableState G s ds → ∀ upd : Update n,
        ((applyUpdate ds upd).cost : ℝ) ≤
          K * (1 + ((applyUpdate ds upd).scanned.card : ℝ) +
            ((applyUpdate ds upd).processed.card : ℝ) *
              Real.log (2 + ((applyUpdate ds upd).processed.card : ℝ))) ∧
        (((∃ u v w, upd = .insert u v w ∧ u ≠ v ∧ G.wt u v = none) ∨
            (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w ≤ w0)) →
          (applyUpdate ds upd).ds.graph = upd.applyTo G ∧
          (applyUpdate ds upd).processed =
            Finset.univ.filter (fun x => (upd.applyTo G).dist s x < G.dist s x) ∧
          (applyUpdate ds upd).processed.card ≤
            subtreeSize s (applyUpdate ds upd).ds.par upd.arc ∧
          (applyUpdate ds upd).scanned.card ≤
            subtreeOut (upd.applyTo G) s (applyUpdate ds upd).ds.par upd.arc) ∧
        (((∃ u v, upd = .delete u v ∧ (G.wt u v).isSome) ∨
            (∃ u v w w0, upd = .reweight u v w ∧ G.wt u v = some w0 ∧ w0 < w)) →
          (applyUpdate ds upd).ds.graph = upd.applyTo G ∧
          (applyUpdate ds upd).processed.card ≤ subtreeSize s ds.par upd.arc ∧
          (applyUpdate ds upd).scanned.card ≤
            subtreeOut G s ds.par upd.arc + subtreeIn G s ds.par upd.arc) := by
  obtain ⟨Good, Φ, h1, h2, h3, h4, h5⟩ := ExactDynamicSSSP.ExpectedUpdate.fibHeap_spec
  exact ExactDynamicSSSP.ExpectedUpdate.EN.update_engine_of ⟨h1, h2, h3, h4, h5⟩
