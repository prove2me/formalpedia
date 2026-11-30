-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_route_drop_zero_visit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:39.523531+00:00
-- url     : https://prove2.me/submissions/6610839f-574e-4dfa-84ae-0171a0f07bc8

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

/-- node at position `k` of the path of `vs` (default `start` out of range). -/
abbrev nd (vs : List (Fin n)) (k : ℕ) : Node n := (nodePath vs).getD k .start

theorem nodePath_length (vs : List (Fin n)) : (nodePath vs).length = vs.length + 2 := by
  simp [nodePath]

theorem getElem_nodePath (vs : List (Fin n)) (k : ℕ) (h : k < (nodePath vs).length) :
    (nodePath vs)[k] = nd vs k := by
  simp [nd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem nd_zero (vs : List (Fin n)) : nd vs 0 = .start := by simp [nd, nodePath]

theorem nd_succ (vs : List (Fin n)) (k : ℕ) (hk : k < vs.length) :
    nd vs (k + 1) = .cust vs[k] := by
  simp only [nd, nodePath, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [hk]

theorem nd_last (vs : List (Fin n)) : nd vs (vs.length + 1) = .finish := by
  simp [nd, nodePath, List.getD_eq_getElem?_getD]

theorem nd_ne_start (vs : List (Fin n)) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ vs.length + 1) :
    nd vs k ≠ .start := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.lt_or_ge j vs.length with hj | hj
  · rw [nd_succ vs j hj]; simp
  · have : j = vs.length := by omega
    subst this; rw [nd_last]; simp

theorem nd_ne_finish (vs : List (Fin n)) (k : ℕ) (h2 : k ≤ vs.length) :
    nd vs k ≠ .finish := by
  rcases k with _ | j
  · rw [nd_zero]; simp
  · rw [nd_succ vs j (by omega)]; simp

theorem getElem?_take_append_drop {α : Type*} (Y : List α) (p s j : ℕ) (h : p + s ≤ Y.length) :
    (Y.take p ++ Y.drop (p + s))[j]? = Y[if j < p then j else j + s]? := by
  have hp : (Y.take p).length = p := by simp; omega
  split_ifs with hj
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]; simp [hj]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop, hp]
    congr 1; omega

theorem nodePath_take_append_drop (vs : List (Fin n)) (p s : ℕ) (h : p + s ≤ vs.length) :
    nodePath (vs.take p ++ vs.drop (p + s)) =
      (nodePath vs).take (p + 1) ++ (nodePath vs).drop (p + 1 + s) := by
  simp only [nodePath, List.map_append, List.take_succ_cons, List.cons_append]
  rw [show p + 1 + s = (p + s) + 1 by omega, List.drop_succ_cons, List.drop_append_of_le_length
    (by simpa using h), List.take_append_of_le_length (by simpa using (show p ≤ vs.length by omega)),
    List.map_take, List.map_drop, List.append_assoc]

theorem nd_take_append_drop (vs : List (Fin n)) (p s k : ℕ) (h : p + s ≤ vs.length) :
    nd (vs.take p ++ vs.drop (p + s)) k = nd vs (if k ≤ p then k else k + s) := by
  simp only [nd, List.getD_eq_getElem?_getD]
  rw [nodePath_take_append_drop vs p s h, getElem?_take_append_drop _ (p + 1) s k
    (by rw [nodePath_length]; omega)]
  congr 2
  split_ifs <;> omega

theorem Route.arc (r : Route I) (k : ℕ) (hk : k ≤ r.visits.length) :
    I.IsArc (nd r.visits k) (nd r.visits (k + 1)) := by
  have h := r.arcs_ok k (by rw [nodePath_length]; omega)
  rwa [getElem_nodePath, getElem_nodePath] at h

theorem Route.window (r : Route I) (k : ℕ) (hk : k ≤ r.visits.length + 1) :
    I.e (nd r.visits k) ≤ r.time k ∧ r.time k ≤ I.l (nd r.visits k) := by
  have h := r.window_ok k (by rw [nodePath_length]; omega)
  rwa [getElem_nodePath] at h

theorem Route.travel (r : Route I) (k : ℕ) (hk : k ≤ r.visits.length) :
    r.time k + I.t (nd r.visits k) (nd r.visits (k + 1)) ≤ r.time (k + 1) := by
  have h := r.travel_ok k (by rw [nodePath_length]; omega)
  rwa [getElem_nodePath, getElem_nodePath] at h

theorem Route.nd_ne_succ (r : Route I) (k : ℕ) (hk : k ≤ r.visits.length) :
    nd r.visits k ≠ nd r.visits (k + 1) := by
  intro h
  have := r.arc k hk
  rw [h] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, -⟩
  · rw [h1] at h2; exact absurd h2 (by simp)
  · exact h1 rfl

theorem Route.time_mono (r : Route I) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r.visits.length + 1) :
    r.time a ≤ r.time b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have := r.travel b (by omega)
    have := I.t_nonneg (nd r.visits b) (nd r.visits (b + 1))
    have := ih (by omega)
    linarith

/-- Path triangle inequality for travel times along a feasible route. -/
theorem Route.time_triangle (hTri : I.TriangleInequality) (r : Route I) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ r.visits.length + 1) (hne : nd r.visits a ≠ nd r.visits b) :
    r.time a + I.t (nd r.visits a) (nd r.visits b) ≤ r.time b := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl hne
  | succ b hab ih =>
    have htr := r.travel b (by omega)
    by_cases hab' : nd r.visits a = nd r.visits b
    · rw [hab']
      have := r.time_mono a b hab (by omega)
      linarith
    · have h1 := ih (by omega) hab'
      have h2 := hTri.1 (nd r.visits a) (nd r.visits b) (nd r.visits (b + 1)) hab'
        (r.nd_ne_succ b (by omega)) hne
      linarith

theorem Route.isArc_of_lt (hTri : I.TriangleInequality) (r : Route I) (a b : ℕ) (hab : a < b)
    (hb : b ≤ r.visits.length + 1) (hne : nd r.visits a ≠ nd r.visits b) :
    I.IsArc (nd r.visits a) (nd r.visits b) := by
  right
  refine ⟨hne, nd_ne_finish _ _ (by omega), nd_ne_start _ _ (by omega) hb, ?_⟩
  have h1 := r.time_triangle hTri a b hab.le hb hne
  have h2 := (r.window a (by omega)).1
  have h3 := (r.window b hb).2
  linarith

/-- the cost of the `k`-th arc of the path of `vs`. -/
abbrev arcC (I : Instance n) (vs : List (Fin n)) (k : ℕ) : ℝ := I.c (nd vs k) (nd vs (k + 1))

theorem Route.cost_eq (r : Route I) :
    r.cost = ∑ k ∈ Finset.range (r.visits.length + 1), arcC I r.visits k := rfl

/-- Path triangle inequality for costs along a feasible route. -/
theorem Route.cost_triangle (hTri : I.TriangleInequality) (r : Route I) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ r.visits.length + 1) (hne : nd r.visits a ≠ nd r.visits b) :
    I.c (nd r.visits a) (nd r.visits b) ≤ ∑ k ∈ Finset.Ico a b, arcC I r.visits k := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl hne
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico a b, arcC I r.visits k :=
      Finset.sum_nonneg (fun _ _ => I.c_nonneg _ _)
    by_cases hab' : nd r.visits a = nd r.visits b
    · rw [hab']; linarith
    · have h1 := ih (by omega) hab'
      have hlt : a < b := lt_of_le_of_ne hab (fun h => hab' (h ▸ rfl))
      have h2 := hTri.2 (nd r.visits a) (nd r.visits b) (nd r.visits (b + 1))
        (r.isArc_of_lt hTri a b hlt (by omega) hab') (r.arc b (by omega))
        (r.isArc_of_lt hTri a (b + 1) (by omega) hb hne)
      linarith

theorem sum_skip (F : ℕ → ℝ) (L p s : ℕ) (hps : p + s ≤ L) (hz : ∀ j < s, F (p + j) = 0) :
    ∑ k ∈ Finset.range (L - s), F (if k < p then k else k + s) = ∑ k ∈ Finset.range L, F k := by
  obtain ⟨u, rfl⟩ : ∃ u, L = p + s + u := ⟨L - (p + s), by omega⟩
  rw [show p + s + u - s = p + u by omega, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range s) (fun j hj => hz j (by simpa using hj))]
  simp only [add_zero]
  congr 1
  · exact Finset.sum_congr rfl (fun k hk => by simp at hk; simp [hk])
  · exact Finset.sum_congr rfl (fun k hk => by rw [if_neg (by omega)]; congr 1; omega)

theorem Route.exists_dropBlock (hTri : I.TriangleInequality) (r : Route I) (p s : ℕ) (hs : 1 ≤ s)
    (hps : p + s ≤ r.visits.length)
    (hne : nd r.visits p ≠ nd r.visits (p + s + 1)) (hzero : ∀ j < s, r.qty (p + j) = 0) :
    ∃ r' : Route I, r'.visits.length + s = r.visits.length ∧
      (∀ i, r'.delivered i = r.delivered i) ∧ r'.cost ≤ r.cost ∧
      r'.visits.Sublist r.visits := by
  set vs := r.visits with hvs
  set vs' := vs.take p ++ vs.drop (p + s) with hvs'
  have hlen : vs'.length + s = vs.length := by simp [vs']; omega
  have hL : vs.length = r.visits.length := rfl
  have hnd : ∀ k, nd vs' k = nd vs (if k ≤ p then k else k + s) :=
    fun k => nd_take_append_drop vs p s k hps
  have hget : ∀ k, vs'[k]? = vs[if k < p then k else k + s]? :=
    fun k => getElem?_take_append_drop vs p s k hps
  refine ⟨Route.mk vs' (fun k => r.qty (if k < p then k else k + s))
    (fun k => r.time (if k ≤ p then k else k + s)) ?_ ?_ ?_ ?_ ?_,
    hlen, ?_, ?_, ?_⟩
  · intro k h
    replace h : _ < vs'.length + 2 := lt_of_lt_of_eq h (nodePath_length vs')
    rw [getElem_nodePath, getElem_nodePath, hnd, hnd]
    by_cases h1 : k + 1 ≤ p
    · rw [if_pos (by omega), if_pos h1]; exact r.arc k (by omega)
    · by_cases h2 : k = p
      · subst h2
        rw [if_pos le_rfl, if_neg h1]
        exact r.isArc_of_lt hTri k (k + 1 + s) (by omega) (by omega)
          (by rwa [show k + 1 + s = k + s + 1 by omega])
      · rw [if_neg (by omega), if_neg h1, show k + 1 + s = k + s + 1 by omega]
        exact r.arc (k + s) (by omega)
  · intro k h
    replace h : _ < vs'.length + 2 := lt_of_lt_of_eq h (nodePath_length vs')
    rw [getElem_nodePath, hnd]
    exact r.window _ (by split_ifs <;> omega)
  · intro k h
    replace h : _ < vs'.length + 2 := lt_of_lt_of_eq h (nodePath_length vs')
    rw [getElem_nodePath, getElem_nodePath, hnd, hnd]
    show r.time _ + _ ≤ r.time _
    by_cases h1 : k + 1 ≤ p
    · rw [if_pos (by omega), if_pos h1]
      exact r.travel k (by omega)
    · by_cases h2 : k = p
      · subst h2
        rw [if_pos le_rfl, if_neg h1]
        exact r.time_triangle hTri k (k + 1 + s) (by omega) (by omega)
          (by rwa [show k + 1 + s = k + s + 1 by omega])
      · rw [if_neg (by omega), if_neg h1, show k + 1 + s = k + s + 1 by omega]
        exact r.travel (k + s) (by omega)
  · intro k hk
    exact r.qty_nonneg _ (by split_ifs <;> omega)
  · show ∑ k ∈ Finset.range vs'.length, r.qty (if k < p then k else k + s) ≤ I.Q
    rw [show vs'.length = vs.length - s by omega,
      sum_skip r.qty vs.length p s hps hzero]
    exact r.capacity_ok
  · intro i
    show ∑ k ∈ Finset.range vs'.length,
        (if vs'[k]? = some i then r.qty (if k < p then k else k + s) else 0) = r.delivered i
    simp only [hget]
    rw [show vs'.length = vs.length - s by omega]
    exact sum_skip (fun k => if vs[k]? = some i then r.qty k else 0) vs.length p s hps
      (fun j hj => by simp [hzero j hj])
  · show ∑ k ∈ Finset.range (vs'.length + 1), arcC I vs' k ≤ r.cost
    rw [r.cost_eq]
    simp only [arcC, hnd]
    obtain ⟨u, hu⟩ : ∃ u, vs.length = p + s + u := ⟨vs.length - (p + s), by omega⟩
    rw [show vs'.length + 1 = p + (1 + u) by omega, ← hvs, hu,
      show p + s + u + 1 = p + ((s + 1) + u) by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_one]
    have e1 : ∑ x ∈ Finset.range p, I.c (nd vs (if x ≤ p then x else x + s))
        (nd vs (if x + 1 ≤ p then x + 1 else x + 1 + s)) =
        ∑ x ∈ Finset.range p, I.c (nd vs x) (nd vs (x + 1)) :=
      Finset.sum_congr rfl (fun x hx => by simp at hx; rw [if_pos (by omega), if_pos (by omega)])
    have e2 : ∑ x ∈ Finset.range u, I.c (nd vs (if p + (1 + x) ≤ p then p + (1 + x) else p + (1 + x) + s))
        (nd vs (if p + (1 + x) + 1 ≤ p then p + (1 + x) + 1 else p + (1 + x) + 1 + s)) =
        ∑ x ∈ Finset.range u, I.c (nd vs (p + (s + 1 + x))) (nd vs (p + (s + 1 + x) + 1)) :=
      Finset.sum_congr rfl (fun x hx => by
        rw [if_neg (by omega), if_neg (by omega)]; congr 2 <;> omega)
    have e3 : (if p + 0 ≤ p then p + 0 else p + 0 + s) = p := by simp
    have e4 : (if p + 0 + 1 ≤ p then p + 0 + 1 else p + 0 + 1 + s) = p + s + 1 := by
      rw [if_neg (by omega)]; omega
    rw [e1, e2, e3, e4]
    have hmid := r.cost_triangle hTri p (p + s + 1) (by omega) (by omega) hne
    rw [Finset.sum_Ico_eq_sum_range, show p + s + 1 - p = s + 1 by omega] at hmid
    simp only [arcC, ← hvs] at hmid
    linarith
  · show vs'.Sublist vs
    conv_rhs => rw [← List.take_append_drop p vs]
    exact (List.drop_sublist_drop_left vs (by omega)).append_left _

theorem sum_two_change (s : Finset ℕ) (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (F G : ℕ → ℝ) (hrest : ∀ k, k ≠ a → k ≠ b → F k = G k) :
    ∑ k ∈ s, F k = ∑ k ∈ s, G k + (F a - G a) + (F b - G b) := by
  have h : ∑ k ∈ s, (F k - G k) = (F a - G a) + (F b - G b) :=
    Finset.sum_eq_add_of_mem a b ha hb hab (fun c _ hc => by rw [hrest c hc.1 hc.2, sub_self])
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- Move the whole quantity of visit `b` to visit `a` of the same customer. -/
theorem Route.exists_moveQty (r : Route I) (a b : ℕ) (ha : a < r.visits.length)
    (hb : b < r.visits.length) (hab : a ≠ b) (hsame : r.visits[a] = r.visits[b]) :
    ∃ r' : Route I, r'.visits = r.visits ∧ r'.qty b = 0 ∧ (∀ k, k ≠ a → k ≠ b → r'.qty k = r.qty k) ∧
      (∀ i, r'.delivered i = r.delivered i) ∧ r'.cost = r.cost := by
  let q : ℕ → ℝ := fun k => if k = b then 0 else if k = a then r.qty a + r.qty b else r.qty k
  have hqa : q a = r.qty a + r.qty b := by simp [q, hab]
  have hqb : q b = 0 := by simp [q]
  have hrest : ∀ k, k ≠ a → k ≠ b → q k = r.qty k := fun k h1 h2 => by simp [q, h1, h2]
  have hma : a ∈ Finset.range r.visits.length := Finset.mem_range.2 ha
  have hmb : b ∈ Finset.range r.visits.length := Finset.mem_range.2 hb
  refine ⟨Route.mk r.visits q r.time r.arcs_ok r.window_ok r.travel_ok ?_ ?_, rfl, hqb, hrest, ?_, rfl⟩
  · intro k hk
    by_cases h1 : k = b
    · rw [h1, hqb]
    · by_cases h2 : k = a
      · rw [h2, hqa]; have := r.qty_nonneg a ha; have := r.qty_nonneg b hb; linarith
      · rw [hrest k h2 h1]; exact r.qty_nonneg k hk
  · rw [sum_two_change _ a b hma hmb hab q r.qty hrest, hqa, hqb]
    have := r.capacity_ok
    linarith
  · intro i
    show ∑ k ∈ Finset.range r.visits.length, (if r.visits[k]? = some i then q k else 0) =
      ∑ k ∈ Finset.range r.visits.length, (if r.visits[k]? = some i then r.qty k else 0)
    rw [sum_two_change _ a b hma hmb hab _ (fun k => if r.visits[k]? = some i then r.qty k else 0)
      (fun k h1 h2 => by simp only [hrest k h1 h2])]
    simp only [hqa, hqb, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hsame]
    split_ifs <;> ring

/-- Remove a visit carrying zero quantity (shortcut), under the triangle inequality. -/
theorem exists_route_drop_zero_visit (hTri : I.TriangleInequality) (r : Route I) (p : ℕ)
    (hp : p < r.visits.length) (hq : r.qty p = 0) :
    ∃ r' : Route I, r'.visits.length < r.visits.length ∧
      (∀ i, r'.delivered i = r.delivered i) ∧ r'.cost ≤ r.cost ∧
      r'.visits.Sublist r.visits := by
  by_cases hne : nd r.visits p = nd r.visits (p + 1 + 1)
  · -- neighbours coincide: merge them as well
    have hp1 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; rw [nd_zero] at hne
        exact absurd hne.symm (nd_ne_start _ _ (by omega) (by omega))
      · exact h
    have hp2 : p + 2 ≤ r.visits.length := by
      by_contra hcon
      have : p + 1 + 1 = r.visits.length + 1 := by omega
      rw [this, nd_last] at hne
      exact nd_ne_finish _ _ (by omega) hne
    have hsame : r.visits[p - 1] = r.visits[p + 1] := by
      have h1 := nd_succ r.visits (p - 1) (by omega)
      have h2 := nd_succ r.visits (p + 1) (by omega)
      rw [show p - 1 + 1 = p by omega] at h1
      rw [h1, h2] at hne
      exact Node.cust.inj hne
    obtain ⟨r1, hv1, hq1b, hq1r, hd1, hc1⟩ :=
      r.exists_moveQty (p - 1) (p + 1) (by omega) (by omega) (by omega) hsame
    have hne' : nd r1.visits p ≠ nd r1.visits (p + 2 + 1) := by
      rw [hv1, hne]
      exact r.nd_ne_succ (p + 1 + 1) (by omega)
    obtain ⟨r2, hl2, hd2, hc2, hm2⟩ := r1.exists_dropBlock hTri p 2 (by omega) (by rw [hv1]; omega)
      hne' (fun j hj => by
        interval_cases j
        · rw [add_zero, hq1r p (by omega) (by omega)]; exact hq
        · exact hq1b)
    refine ⟨r2, by rw [hv1] at hl2; omega, fun i => by rw [hd2, hd1], by rw [← hc1]; exact hc2,
      by rw [← hv1]; exact hm2⟩
  · obtain ⟨r2, hl2, hd2, hc2, hm2⟩ := r.exists_dropBlock hTri p 1 le_rfl (by omega) hne
      (fun j hj => by interval_cases j; simpa using hq)
    exact ⟨r2, by omega, hd2, hc2, hm2⟩

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (r : Route I) (p : ℕ) (hp : p < r.visits.length) (hq : r.qty p = 0) :
    ∃ r' : Route I, r'.visits.length < r.visits.length ∧
      (∀ i, r'.delivered i = r.delivered i) ∧ r'.cost ≤ r.cost ∧
      r'.visits.Sublist r.visits :=
  exists_route_drop_zero_visit hTri r p hp hq
