-- Prove2me | solution 1 for MVBlossoms.threshold_component
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:53:03.345061+00:00
-- url     : https://prove2.me/submissions/d8ea0ddb-9600-4c78-94cb-501eac575284

import Mathlib
import Definitions.hex_60.hex_ec.Def_MVBlossoms_edgeTenacity
import Definitions.hex_e2.hex_17.Def_MVBlossoms_lm
import Definitions.hex_21.hex_9b.Def_MVBlossoms_tm
import Definitions.hex_6e.hex_9d.Def_MVBlossoms_IsBase
import Definitions.hex_0a.hex_57.Def_MVBlossoms_blossom

/- Sequence representation, splicing, level attainment and matched-edge facts
   adapted from shivm, Prove2Me e83ba746-6b71-4f6e-8407-902dc73d9d1a, Apache-2.0. -/
namespace Aux_MVB

open MVBlossoms SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem alt_parity {S : Set (Sym2 V)} (l : List (Sym2 V))
    (hc : l.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)))
    (h0 : ∀ (h : 0 < l.length), l[0] ∉ S) :
    ∀ (k : ℕ) (hk : k < l.length), (l[k] ∈ S ↔ Odd k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨fun h => absurd h (h0 hk), fun h => absurd h (by decide)⟩
  | succ k ih =>
    intro hk
    have hR := hc.getElem k hk
    have ih' := ih (by omega)
    rw [Nat.odd_add_one]
    constructor
    · intro h hk'
      exact (hR.mp (ih'.mpr hk')) h
    · intro h
      by_contra h'
      exact h (ih'.mp (hR.mpr h'))

theorem first_not_mem (M : G.Subgraph) {f x : V} (hf : BergeMatching.Core.IsNeutral M f)
    (p : G.Walk f x) : ∀ (h : 0 < p.edges.length), p.edges[0] ∉ M.edgeSet := by
  cases p with
  | nil => intro h; simp at h
  | cons hadj q =>
    intro _
    simp only [Walk.edges_cons, List.getElem_cons_zero]
    exact fun hm => hf _ hm (Sym2.mem_mk_left _ _)

theorem edges_getElem' {f x : V} (p : G.Walk f x) (n : ℕ) (h : n < p.edges.length) :
    p.edges[n] = s(p.getVert n, p.getVert (n + 1)) := by
  have h' : n < p.darts.length := by
    rw [Walk.length_darts]; rwa [Walk.length_edges] at h
  have e := Walk.darts_getElem_eq_getVert n h'
  simp only [Walk.edges, List.getElem_map, e]
  try rfl

theorem walk_parity (M : G.Subgraph) {f x : V} (hf : BergeMatching.Core.IsNeutral M f)
    (p : G.Walk f x) (halt : BergeMatching.Core.IsAlternatingWrt M.edgeSet p) (k : ℕ)
    (hk : k < p.length) : s(p.getVert k, p.getVert (k + 1)) ∈ M.edgeSet ↔ Odd k := by
  have hk' : k < p.edges.length := by rw [Walk.length_edges]; exact hk
  rw [← edges_getElem' p k hk']
  exact alt_parity p.edges halt.2 (first_not_mem M hf p) k hk'

theorem attain (M : G.Subgraph) (v : V) (P : ℕ → Prop)
    (h : (⨅ (f : V) (p : G.Walk f v) (_ : IsAltPathFromUnmatched M p) (_ : P p.length),
      (p.length : ℕ∞)) ≠ ⊤) :
    ∃ (f : V) (p : G.Walk f v), IsAltPathFromUnmatched M p ∧ P p.length ∧
      (p.length : ℕ∞) = ⨅ (f : V) (p : G.Walk f v) (_ : IsAltPathFromUnmatched M p)
        (_ : P p.length), (p.length : ℕ∞) := by
  classical
  have hne : ∃ n, ∃ (f : V) (p : G.Walk f v), IsAltPathFromUnmatched M p ∧ P p.length ∧
      p.length = n := by
    by_contra hcon
    apply h
    simp only [iInf_eq_top]
    intro f p hp hP
    exact absurd ⟨p.length, f, p, hp, hP, rfl⟩ hcon
  obtain ⟨f, p, hp, hP, hlen⟩ := Nat.find_spec hne
  refine ⟨f, p, hp, hP, le_antisymm ?_ ?_⟩
  · apply le_iInf; intro f'; apply le_iInf; intro p'; apply le_iInf; intro hp'
    apply le_iInf; intro hP'
    rw [hlen]
    exact_mod_cast Nat.find_min' hne ⟨f', p', hp', hP', rfl⟩
  · exact iInf_le_of_le f (iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le hP le_rfl)))

theorem attain_odd (M : G.Subgraph) {u : V} (h : oddLevel M u ≠ ⊤) :
    ∃ (f : V) (p : G.Walk f u), IsAltPathFromUnmatched M p ∧ Odd p.length ∧
      (p.length : ℕ∞) = oddLevel M u :=
  attain M u Odd h

theorem attain_even (M : G.Subgraph) {u : V} (h : evenLevel M u ≠ ⊤) :
    ∃ (f : V) (p : G.Walk f u), IsAltPathFromUnmatched M p ∧ Even p.length ∧
      (p.length : ℕ∞) = evenLevel M u :=
  attain M u Even h

/-! ### Sequences -/

/-- An alternating path from an unmatched vertex, as a sequence of vertices. -/
def APath (M : G.Subgraph) (n : ℕ) (x : ℕ → V) : Prop :=
  (∀ i < n, G.Adj (x i) (x (i + 1))) ∧ (∀ i j, i ≤ n → j ≤ n → x i = x j → i = j) ∧
    BergeMatching.Core.IsNeutral M (x 0) ∧
    (∀ i < n, (s(x i, x (i + 1)) ∈ M.edgeSet ↔ i % 2 = 1))

theorem APath.prefix {M : G.Subgraph} {n : ℕ} {x : ℕ → V} (h : APath M n x) {k : ℕ}
    (hk : k ≤ n) : APath M k x :=
  ⟨fun i hi => h.1 i (by omega), fun i j hi hj e => h.2.1 i j (by omega) (by omega) e, h.2.2.1,
    fun i hi => h.2.2.2 i (by omega)⟩

theorem apath_of_walk (M : G.Subgraph) {f v : V} (p : G.Walk f v)
    (hp : IsAltPathFromUnmatched M p) : APath M p.length p.getVert := by
  refine ⟨fun i hi => p.adj_getVert_succ hi, fun i j hi hj h => hp.2.1.getVert_injOn hi hj h,
    ?_, fun i hi => ?_⟩
  · rw [Walk.getVert_zero]; exact hp.1
  · rw [walk_parity M hp.1 p hp.2.2 i hi, Nat.odd_iff]

theorem walk_of_seq {n : ℕ} {x : ℕ → V} (h : ∀ i < n, G.Adj (x i) (x (i + 1))) :
    ∃ p : G.Walk (x 0) (x n), p.length = n ∧ ∀ i ≤ n, p.getVert i = x i := by
  induction n generalizing x with
  | zero =>
    refine ⟨Walk.nil, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    obtain ⟨q, hq, hqx⟩ := ih (x := fun i => x (i + 1)) (fun i hi => h (i + 1) (by omega))
    refine ⟨Walk.cons (h 0 (by omega)) q, by rw [Walk.length_cons, hq], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [Walk.getVert_cons_succ]; exact hqx i (by omega)

theorem alt_of_getVert (M : G.Subgraph) {a b : V} (p : G.Walk a b) {n : ℕ} {x : ℕ → V}
    (hn : p.length = n) (hx : ∀ i ≤ n, p.getVert i = x i) (hA : APath M n x) :
    IsAltPathFromUnmatched M p := by
  have hpath : p.IsPath := by
    rw [← Walk.IsPath.getVert_injOn_iff]
    intro i hi j hj h
    simp only [Set.mem_ofPred_eq] at hi hj
    rw [hx i (by omega), hx j (by omega)] at h
    exact hA.2.1 i j (by omega) (by omega) h
  refine ⟨?_, hpath, hpath.isTrail, ?_⟩
  · have : a = x 0 := by rw [← hx 0 (Nat.zero_le _), Walk.getVert_zero]
    rw [this]; exact hA.2.2.1
  · rw [List.isChain_iff_getElem]
    intro t ht
    have hlen : p.edges.length = n := by rw [Walk.length_edges, hn]
    rw [edges_getElem' p t (by omega), edges_getElem' p (t + 1) ht]
    rw [hx t (by omega), hx (t + 1) (by omega), hx (t + 1 + 1) (by omega)]
    rw [hA.2.2.2 t (by omega), hA.2.2.2 (t + 1) (by omega)]
    omega

theorem splice_bwd (M : G.Subgraph) {n m L j k : ℕ} {x y : ℕ → V} (hx : APath M n x)
    (hy : APath M m y) (hL : L ≤ m) (hkj : k ≤ j) (hj : j ≤ n) (hyx : y L = x j)
    (hpar : L % 2 ≠ j % 2) (havoid : ∀ s < L, ∀ i, k ≤ i → i ≤ j → y s ≠ x i) :
    ∃ z : ℕ → V, APath M (L + (j - k)) z ∧ z (L + (j - k)) = x k ∧
      (∀ t ≤ L, z t = y t) ∧ (∀ t, L ≤ t → z t = x (j - (t - L))) := by
  classical
  let z : ℕ → V := fun t => if t ≤ L then y t else x (j - (t - L))
  have z1 : ∀ t, t ≤ L → z t = y t := fun t ht => if_pos ht
  have z2 : ∀ t, L ≤ t → z t = x (j - (t - L)) := by
    intro t ht
    by_cases h : t ≤ L
    · have e : t = L := le_antisymm h ht
      rw [e, z1 L le_rfl, hyx, Nat.sub_self, Nat.sub_zero]
    · exact if_neg h
  refine ⟨z, ⟨?_, ?_, ?_, ?_⟩, ?_, z1, z2⟩
  · intro t ht
    by_cases h : t < L
    · rw [z1 t h.le, z1 (t + 1) h]; exact hy.1 t (by omega)
    · rw [z2 t (by omega), z2 (t + 1) (by omega)]
      have e : j - (t - L) = (j - (t + 1 - L)) + 1 := by omega
      rw [e]; exact (hx.1 (j - (t + 1 - L)) (by omega)).symm
  · intro a b ha hb hab
    rcases le_or_gt a L with h1 | h1 <;> rcases le_or_gt b L with h2 | h2
    · rw [z1 a h1, z1 b h2] at hab; exact hy.2.1 a b (by omega) (by omega) hab
    · rw [z1 a h1, z2 b h2.le] at hab
      rcases lt_or_eq_of_le h1 with h3 | h3
      · exact absurd hab (havoid a h3 (j - (b - L)) (by omega) (by omega))
      · rw [h3, hyx] at hab
        have := hx.2.1 _ _ hj (by omega) hab; omega
    · rw [z2 a h1.le, z1 b h2] at hab
      rcases lt_or_eq_of_le h2 with h3 | h3
      · exact absurd hab.symm (havoid b h3 (j - (a - L)) (by omega) (by omega))
      · rw [h3, hyx] at hab
        have := hx.2.1 _ _ (by omega) hj hab; omega
    · rw [z2 a h1.le, z2 b h2.le] at hab
      have := hx.2.1 _ _ (by omega) (by omega) hab; omega
  · rw [z1 0 (Nat.zero_le _)]; exact hy.2.2.1
  · intro t ht
    by_cases h : t < L
    · rw [z1 t h.le, z1 (t + 1) h]; exact hy.2.2.2 t (by omega)
    · rw [z2 t (by omega), z2 (t + 1) (by omega)]
      have e : j - (t - L) = (j - (t + 1 - L)) + 1 := by omega
      rw [e, Sym2.eq_swap, hx.2.2.2 (j - (t + 1 - L)) (by omega)]; omega
  · rw [z2 (L + (j - k)) (by omega)]; congr 1; omega

/-! ### Levels by parity -/

noncomputable def lv (M : G.Subgraph) (v : V) (k : ℕ) : ℕ∞ :=
  if k % 2 = 0 then evenLevel M v else oddLevel M v

theorem lv_congr (M : G.Subgraph) (v : V) {a b : ℕ} (h : a % 2 = b % 2) :
    lv M v a = lv M v b := by
  unfold lv; rw [h]

theorem ten_lv (M : G.Subgraph) (v : V) (k : ℕ) : tenacity M v = lv M v k + lv M v (k + 1) := by
  unfold tenacity lv
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg (by omega), if_pos (by omega), add_comm]

theorem level_le' (M : G.Subgraph) (P : ℕ → Prop) {n : ℕ} {x : ℕ → V} (hA : APath M n x)
    (hP : P n) :
    (⨅ (f : V) (p : G.Walk f (x n)) (_ : IsAltPathFromUnmatched M p) (_ : P p.length),
      (p.length : ℕ∞)) ≤ n := by
  obtain ⟨p, hp, hpx⟩ := walk_of_seq hA.1
  have halt := alt_of_getVert M p hp hpx hA
  have hP' : P p.length := by rw [hp]; exact hP
  refine iInf_le_of_le (x 0) (iInf_le_of_le p (iInf_le_of_le halt (iInf_le_of_le hP' ?_)))
  exact le_of_eq (by rw [hp])

theorem lv_le (M : G.Subgraph) {n k : ℕ} {x : ℕ → V} (hA : APath M n x) (h : n % 2 = k % 2) :
    lv M (x n) k ≤ n := by
  unfold lv
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [if_pos hk]
    exact level_le' M Even hA (Nat.even_iff.mpr (by omega))
  · rw [if_neg (by omega)]
    exact level_le' M Odd hA (Nat.odd_iff.mpr (by omega))

theorem lv_attain (M : G.Subgraph) {v : V} {k : ℕ} (h : lv M v k ≠ ⊤) :
    ∃ (m : ℕ) (y : ℕ → V), APath M m y ∧ y m = v ∧ m % 2 = k % 2 ∧ lv M v k = m := by
  unfold lv at h ⊢
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [if_pos hk] at h
    rw [if_pos hk]
    obtain ⟨f, p, hp, hev, hlen⟩ := attain_even M h
    exact ⟨p.length, p.getVert, apath_of_walk M p hp, p.getVert_length,
      by rw [hk]; exact Nat.even_iff.mp hev, hlen.symm⟩
  · rw [if_neg (by omega)] at h
    rw [if_neg (by omega)]
    obtain ⟨f, p, hp, hod, hlen⟩ := attain_odd M h
    exact ⟨p.length, p.getVert, apath_of_walk M p hp, p.getVert_length,
      by rw [hk]; exact Nat.odd_iff.mp hod, hlen.symm⟩

/-! ### Limited BFS honesty (sequence form) -/

theorem lv_even (M : G.Subgraph) (v : V) {k : ℕ} (hk : k % 2 = 0) : lv M v k = evenLevel M v := by
  unfold lv; rw [if_pos hk]


theorem lv_odd (M : G.Subgraph) (v : V) {k : ℕ} (hk : k % 2 = 1) : lv M v k = oddLevel M v := by
  unfold lv; rw [if_neg (by omega)]


theorem extend_seq (M : G.Subgraph) {n : ℕ} {x : ℕ → V} (hA : APath M n x) {w : V}
    (hadj : G.Adj (x n) w) (hpar : s(x n, w) ∈ M.edgeSet ↔ n % 2 = 1)
    (hnot : ∀ i ≤ n, x i ≠ w) :
    ∃ z : ℕ → V, APath M (n + 1) z ∧ z (n + 1) = w ∧ ∀ i ≤ n, z i = x i := by
  classical
  let z : ℕ → V := fun t => if t ≤ n then x t else w
  have z1 : ∀ t, t ≤ n → z t = x t := fun t ht => if_pos ht
  have z2 : z (n + 1) = w := if_neg (by omega)
  refine ⟨z, ⟨?_, ?_, ?_, ?_⟩, z2, z1⟩
  · intro t ht
    rcases Nat.lt_or_ge t n with h | h
    · rw [z1 t h.le, z1 (t + 1) h]; exact hA.1 t h
    · obtain rfl : t = n := by omega
      rw [z1 t le_rfl, z2]; exact hadj
  · intro a b ha hb hab
    rcases Nat.lt_or_ge a (n + 1) with h1 | h1 <;> rcases Nat.lt_or_ge b (n + 1) with h2 | h2
    · rw [z1 a (by omega), z1 b (by omega)] at hab
      exact hA.2.1 a b (by omega) (by omega) hab
    · obtain rfl : b = n + 1 := by omega
      rw [z1 a (by omega), z2] at hab
      exact absurd hab (hnot a (by omega))
    · obtain rfl : a = n + 1 := by omega
      rw [z1 b (by omega), z2] at hab
      exact absurd hab.symm (hnot b (by omega))
    · omega
  · rw [z1 0 (Nat.zero_le _)]; exact hA.2.2.1
  · intro t ht
    rcases Nat.lt_or_ge t n with h | h
    · rw [z1 t h.le, z1 (t + 1) h]; exact hA.2.2.2 t h
    · obtain rfl : t = n := by omega
      rw [z1 t le_rfl, z2]; exact hpar


end Aux_MVB


namespace Aux_MV1

open MVBlossoms SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem alt_parity {S : Set (Sym2 V)} (l : List (Sym2 V))
    (hc : l.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)))
    (h0 : ∀ (h : 0 < l.length), l[0] ∉ S) :
    ∀ (k : ℕ) (hk : k < l.length), (l[k] ∈ S ↔ Odd k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨fun h => absurd h (h0 hk), fun h => absurd h (by decide)⟩
  | succ k ih =>
    intro hk
    have hR := hc.getElem k hk
    have ih' := ih (by omega)
    rw [Nat.odd_add_one]
    constructor
    · intro h hk'
      exact (hR.mp (ih'.mpr hk')) h
    · intro h
      by_contra h'
      exact h (ih'.mp (hR.mpr h'))

theorem first_not_mem (M : G.Subgraph) {f x : V} (hf : BergeMatching.Core.IsNeutral M f)
    (p : G.Walk f x) : ∀ (h : 0 < p.edges.length), p.edges[0] ∉ M.edgeSet := by
  cases p with
  | nil => intro h; simp at h
  | cons hadj q =>
    intro _
    simp only [Walk.edges_cons, List.getElem_cons_zero]
    exact fun hm => hf _ hm (Sym2.mem_mk_left _ _)

theorem edges_getElem' {f x : V} (p : G.Walk f x) (n : ℕ) (h : n < p.edges.length) :
    p.edges[n] = s(p.getVert n, p.getVert (n + 1)) := by
  have h' : n < p.darts.length := by
    rw [Walk.length_darts]; rwa [Walk.length_edges] at h
  have e := Walk.darts_getElem_eq_getVert n h'
  simp only [Walk.edges, List.getElem_map, e]
  try rfl

theorem walk_parity (M : G.Subgraph) {f x : V} (hf : BergeMatching.Core.IsNeutral M f)
    (p : G.Walk f x) (halt : BergeMatching.Core.IsAlternatingWrt M.edgeSet p) (k : ℕ)
    (hk : k < p.length) : s(p.getVert k, p.getVert (k + 1)) ∈ M.edgeSet ↔ Odd k := by
  have hk' : k < p.edges.length := by rw [Walk.length_edges]; exact hk
  rw [← edges_getElem' p k hk']
  exact alt_parity p.edges halt.2 (first_not_mem M hf p) k hk'

theorem last_not_mem (M : G.Subgraph) {f x : V} (hf : BergeMatching.Core.IsNeutral M f)
    (p : G.Walk f x) (hc : p.edges.IsChain (fun e e' => (e ∈ M.edgeSet ↔ e' ∉ M.edgeSet)))
    (hodd : Odd p.length) : ∀ e ∈ p.edges.getLast?, e ∉ M.edgeSet := by
  intro e he
  rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at he
  obtain ⟨hlt, rfl⟩ := he
  intro hm
  have h1 := (alt_parity p.edges hc (first_not_mem M hf p) _ hlt).mp hm
  rw [Walk.length_edges] at h1
  have h2 := Nat.odd_iff.mp h1
  have h3 := Nat.odd_iff.mp hodd
  omega

theorem match_unique (M : G.Subgraph) (hM : M.IsMatching) {v w u : V}
    (h1 : s(v, w) ∈ M.edgeSet) (h2 : s(v, u) ∈ M.edgeSet) : w = u := by
  rw [Subgraph.mem_edgeSet] at h1 h2
  exact (hM (M.edge_vert h1)).unique h1 h2

theorem not_mem_support (M : G.Subgraph) (hM : M.IsMatching) {f u v : V}
    (hf : BergeMatching.Core.IsNeutral M f) (p : G.Walk f u) (hp : p.IsPath)
    (halt : BergeMatching.Core.IsAlternatingWrt M.edgeSet p) (hodd : Odd p.length)
    (huv : s(u, v) ∈ M.edgeSet) : v ∉ p.support := by
  intro hv
  obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hvu : v ≠ u := (M.adj_sub (Subgraph.mem_edgeSet.mp huv)).ne.symm
  have huv' : s(v, u) ∈ M.edgeSet := by rw [Sym2.eq_swap]; exact huv
  have hjL : j ≠ p.length := by
    intro e
    rw [e, Walk.getVert_length] at hj
    exact hvu hj.symm
  have hj0 : j ≠ 0 := by
    intro e
    rw [e, Walk.getVert_zero] at hj
    have : f ∈ s(u, v) := by rw [hj]; exact Sym2.mem_mk_right u v
    exact hf _ huv this
  have hjlt : j < p.length := lt_of_le_of_ne hjle hjL
  have hoddL := Nat.odd_iff.mp hodd
  rcases Nat.even_or_odd j with hje | hjo
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hje' := Nat.even_iff.mp hje
    have hodd_i : Odd i := Nat.odd_iff.mpr (by omega)
    have hm := (walk_parity M hf p halt i (by omega)).mpr hodd_i
    rw [hj] at hm
    have hm' : s(v, p.getVert i) ∈ M.edgeSet := by rw [Sym2.eq_swap]; exact hm
    have hiu := match_unique M hM hm' huv'
    have hinj := hp.getVert_injOn (show i ≤ p.length by omega) (show p.length ≤ p.length from le_rfl)
      (by rw [hiu, Walk.getVert_length])
    omega
  · have hm := (walk_parity M hf p halt j hjlt).mpr hjo
    rw [hj] at hm
    have hiu := match_unique M hM hm huv'
    have hinj := hp.getVert_injOn (show j + 1 ≤ p.length by omega)
      (show p.length ≤ p.length from le_rfl) (by rw [hiu, Walk.getVert_length])
    have hjo' := Nat.odd_iff.mp hjo
    omega

theorem extend (M : G.Subgraph) (hM : M.IsMatching) {f u v : V} (p : G.Walk f u)
    (hp : IsAltPathFromUnmatched M p) (hodd : Odd p.length) (huv : s(u, v) ∈ M.edgeSet)
    (hadj : G.Adj u v) :
    IsAltPathFromUnmatched M (p.concat hadj) ∧ Even (p.concat hadj).length := by
  have hnot := not_mem_support M hM hp.1 p hp.2.1 hp.2.2 hodd huv
  have hpath : (p.concat hadj).IsPath := (Walk.concat_isPath_iff hadj).mpr ⟨hp.2.1, hnot⟩
  refine ⟨⟨hp.1, hpath, hpath.isTrail, ?_⟩, ?_⟩
  · rw [Walk.edges_concat, List.concat_eq_append, List.isChain_append]
    refine ⟨hp.2.2.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
    have hxn := last_not_mem M hp.1 p hp.2.2.2 hodd x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact ⟨fun h => absurd h hxn, fun h => absurd huv h⟩
  · rw [Walk.length_concat]
    exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)

theorem restrict (M : G.Subgraph) (hM : M.IsMatching) {f u v : V} (q : G.Walk f v)
    (hq : IsAltPathFromUnmatched M q) (heven : Even q.length) (huv : s(u, v) ∈ M.edgeSet) :
    ∃ q' : G.Walk f u, IsAltPathFromUnmatched M q' ∧ Odd q'.length ∧ q'.length + 1 = q.length := by
  have huv' : s(v, u) ∈ M.edgeSet := by rw [Sym2.eq_swap]; exact huv
  cases q with
  | nil =>
    exfalso
    exact hq.1 _ huv (Sym2.mem_mk_right _ _)
  | cons h q₁ =>
    obtain ⟨x, q₀, h₀, he⟩ := Walk.exists_cons_eq_concat h q₁
    rw [he] at hq heven ⊢
    have hlen0 : (q₀.concat h₀).length = q₀.length + 1 := Walk.length_concat q₀ h₀
    rw [hlen0] at heven
    have hodd0 : Odd q₀.length := Nat.odd_iff.mpr (by have := Nat.even_iff.mp heven; omega)
    have hchain := hq.2.2.2
    rw [Walk.edges_concat, List.concat_eq_append, List.isChain_append] at hchain
    obtain ⟨hc0, _, hj⟩ := hchain
    have hpath0 : q₀.IsPath := ((Walk.concat_isPath_iff h₀).mp hq.2.1).1
    have hxv : s(x, v) ∈ M.edgeSet := by
      have hne : q₀.edges ≠ [] := by
        intro hnil
        have h4 := congrArg List.length hnil
        rw [Walk.length_edges, List.length_nil] at h4
        have h5 := Nat.odd_iff.mp hodd0
        omega
      obtain ⟨e, he'⟩ : ∃ e, q₀.edges.getLast? = some e := by
        cases hl : q₀.edges.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
        | some e => exact ⟨e, rfl⟩
      have hmem : e ∈ q₀.edges.getLast? := Option.mem_def.mpr he'
      have hen := last_not_mem M hq.1 q₀ hc0 hodd0 e hmem
      have hR := hj e hmem (s(x, v)) (by simp)
      by_contra hcon
      exact hen (hR.mpr hcon)
    have hxv' : s(v, x) ∈ M.edgeSet := by rw [Sym2.eq_swap]; exact hxv
    have hxu : x = u := match_unique M hM hxv' huv'
    subst hxu
    refine ⟨q₀, ⟨hq.1, hpath0, hpath0.isTrail, hc0⟩, hodd0, ?_⟩
    rw [hlen0]

theorem attain (M : G.Subgraph) (v : V) (P : ℕ → Prop)
    (h : (⨅ (f : V) (p : G.Walk f v) (_ : IsAltPathFromUnmatched M p) (_ : P p.length),
      (p.length : ℕ∞)) ≠ ⊤) :
    ∃ (f : V) (p : G.Walk f v), IsAltPathFromUnmatched M p ∧ P p.length ∧
      (p.length : ℕ∞) = ⨅ (f : V) (p : G.Walk f v) (_ : IsAltPathFromUnmatched M p)
        (_ : P p.length), (p.length : ℕ∞) := by
  classical
  have hne : ∃ n, ∃ (f : V) (p : G.Walk f v), IsAltPathFromUnmatched M p ∧ P p.length ∧
      p.length = n := by
    by_contra hcon
    apply h
    simp only [iInf_eq_top]
    intro f p hp hP
    exact absurd ⟨p.length, f, p, hp, hP, rfl⟩ hcon
  obtain ⟨f, p, hp, hP, hlen⟩ := Nat.find_spec hne
  refine ⟨f, p, hp, hP, le_antisymm ?_ ?_⟩
  · apply le_iInf; intro f'; apply le_iInf; intro p'; apply le_iInf; intro hp'
    apply le_iInf; intro hP'
    rw [hlen]
    exact_mod_cast Nat.find_min' hne ⟨f', p', hp', hP', rfl⟩
  · exact iInf_le_of_le f (iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le hP le_rfl)))

theorem attain_odd (M : G.Subgraph) {u : V} (h : oddLevel M u ≠ ⊤) :
    ∃ (f : V) (p : G.Walk f u), IsAltPathFromUnmatched M p ∧ Odd p.length ∧
      (p.length : ℕ∞) = oddLevel M u :=
  attain M u Odd h

theorem attain_even (M : G.Subgraph) {u : V} (h : evenLevel M u ≠ ⊤) :
    ∃ (f : V) (p : G.Walk f u), IsAltPathFromUnmatched M p ∧ Even p.length ∧
      (p.length : ℕ∞) = evenLevel M u :=
  attain M u Even h

theorem odd_le (M : G.Subgraph) {f u : V} (p : G.Walk f u) (hp : IsAltPathFromUnmatched M p)
    (hodd : Odd p.length) : oddLevel M u ≤ p.length := by
  unfold oddLevel
  exact iInf_le_of_le f (iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le hodd le_rfl)))

theorem even_le (M : G.Subgraph) {f u : V} (p : G.Walk f u) (hp : IsAltPathFromUnmatched M p)
    (heven : Even p.length) : evenLevel M u ≤ p.length := by
  unfold evenLevel
  exact iInf_le_of_le f (iInf_le_of_le p (iInf_le_of_le hp (iInf_le_of_le heven le_rfl)))

theorem even_eq (M : G.Subgraph) (hM : M.IsMatching) {u v : V} (huv : s(u, v) ∈ M.edgeSet)
    (hfu : oddLevel M u ≠ ⊤) : evenLevel M v = oddLevel M u + 1 := by
  have hadj : G.Adj u v := M.adj_sub (Subgraph.mem_edgeSet.mp huv)
  obtain ⟨f, p, hp, hodd, hlen⟩ := attain_odd M hfu
  obtain ⟨hP, heven⟩ := extend M hM p hp hodd huv hadj
  have hle : evenLevel M v ≤ oddLevel M u + 1 := by
    calc evenLevel M v ≤ ((p.concat hadj).length : ℕ∞) := even_le M _ hP heven
      _ = oddLevel M u + 1 := by rw [Walk.length_concat, ← hlen, Nat.cast_add, Nat.cast_one]
  apply le_antisymm hle
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hfu
  have h1 : oddLevel M u + 1 ≠ ⊤ := by
    rw [← ha]
    exact_mod_cast ENat.natCast_ne_top (a + 1)
  have hfv : evenLevel M v ≠ ⊤ := ne_top_of_le_ne_top h1 hle
  obtain ⟨f', q, hq, hev, hqlen⟩ := attain_even M hfv
  obtain ⟨q', hq', hodd', hlen'⟩ := restrict M hM q hq hev huv
  rw [← hqlen, ← hlen']
  have := odd_le M q' hq' hodd'
  push_cast
  exact add_le_add this le_rfl

end Aux_MV1

namespace Aux_MVB
open MVBlossoms SimpleGraph
variable {V : Type} {G : SimpleGraph V}
theorem exists_greatest (P : ℕ → Prop) {N a0 : ℕ} (h0 : a0 ≤ N) (hP : P a0) :
    ∃ a, a ≤ N ∧ P a ∧ ∀ k, a < k → k ≤ N → ¬ P k := by
  classical
  exact ⟨Nat.findGreatest P N, Nat.findGreatest_le N, Nat.findGreatest_spec h0 hP,
    fun k hk hkN => Nat.findGreatest_is_greatest hk hkN⟩

theorem lm_le (M : G.Subgraph) {N : ℕ} {z : ℕ → V} (hz : APath M N z) (hN : 0 < N)
    (hneu : BergeMatching.Core.IsNeutral M (z N)) : lm M ≤ N := by
  obtain ⟨p, hp, hpx⟩ := walk_of_seq hz.1
  have halt := alt_of_getVert M p hp hpx hz
  have hpos : 0 < p.length := by omega
  unfold lm
  refine iInf_le_of_le (z 0) (iInf_le_of_le (z N) (iInf_le_of_le p (iInf_le_of_le halt
    (iInf_le_of_le hneu (iInf_le_of_le hpos ?_)))))
  exact le_of_eq (by rw [hp])

end Aux_MVB

namespace MVThreshold
open Aux_MVB MVBlossoms SimpleGraph BergeMatching.Core
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {V : Type} {G : SimpleGraph V} (M : G.Subgraph)
lemma meq (hM : M.IsMatching) {a b : V} (h : s(a,b) ∈ M.edgeSet) :
    evenLevel M b = oddLevel M a + 1 := by
  by_cases ho : oddLevel M a = ⊤
  · rw [ho,top_add]
    by_contra hne
    obtain ⟨f,p,hp,he,_⟩ := Aux_MV1.attain_even M hne
    obtain ⟨r,hr,hh,_⟩ := Aux_MV1.restrict M hM p hp he h
    exact (ENat.natCast_ne_top r.length) (top_le_iff.mp (ho ▸ Aux_MV1.odd_le M r hr hh))
  · exact Aux_MV1.even_eq M hM h ho

lemma teq (hM : M.IsMatching) {a b : V} (h : s(a,b) ∈ M.edgeSet) :
    tenacity M a = edgeTenacity M a b ∧ tenacity M b = edgeTenacity M a b := by
  have h' : s(b,a) ∈ M.edgeSet := by rwa [Sym2.eq_swap]
  unfold tenacity edgeTenacity
  rw [if_pos h,meq M hM h,meq M hM h']
  constructor <;> ac_rfl

lemma un_zero {f : V} (hf : IsNeutral M f) : evenLevel M f = 0 := by
  have hp : APath M 0 (fun _ => f) :=
    ⟨by intro i hi; omega,by intro i j hi hj _; omega,hf,by intro i hi; omega⟩
  have h := lv_le M (k:=0) hp rfl
  rw [lv_even M f rfl,Nat.cast_zero] at h
  exact le_antisymm h (by simp)

lemma odd_bound {a b : V} (hadj : G.Adj a b) (hu : s(a,b) ∉ M.edgeSet) :
    min (evenLevel M a) (oddLevel M a) ≤ evenLevel M b + 1 := by
  by_cases ht : evenLevel M b = ⊤
  · simp [ht]
  obtain ⟨f,p,hp,he,hb⟩ := attain_even M ht
  have hx := apath_of_walk M p hp
  by_cases h : ∃ i ≤ p.length, p.getVert i = a
  · obtain ⟨i,hi,rfl⟩ := h
    have h1 := lv_le M (hx.prefix hi) rfl
    refine le_trans ?_ (h1.trans ?_)
    · unfold lv; split <;> simp
    · rw [←hb]; exact le_trans (by exact_mod_cast hi : (i:ℕ∞) ≤ p.length) le_self_add
  push Not at h
  have hadj' : G.Adj (p.getVert p.length) a := by simpa using hadj.symm
  have he' := Nat.even_iff.mp he
  obtain ⟨z,hz,hz',_⟩ := extend_seq M hx hadj' (by
    rw [Walk.getVert_length, Sym2.eq_swap]; exact iff_of_false hu (by omega)) h
  have hi := lv_le M (k:=1) hz (by omega)
  rw [hz',lv_odd M _ rfl, Nat.cast_add,Nat.cast_one,hb] at hi
  exact (min_le_right _ _).trans hi

lemma notfree {a b : V} (h : s(a,b) ∈ M.edgeSet) : ¬IsNeutral M a :=
  fun hf => hf _ h (by simp)

lemma swapped {a b : V} (h : s(a,b) ∈ M.edgeSet) : s(b,a) ∈ M.edgeSet := by
  rwa [Sym2.eq_swap]

def Hi (t : ℕ) (a : V) := IsNeutral M a ∨ (t:ℕ∞) < tenacity M a
def C (t : ℕ) := Relation.EqvGen (fun a b => G.Adj a b ∧ edgeTenacity M a b ≤ t)
def Same (t : ℕ) (a b : V) := a = b ∨ lm M ≤ t ∧ IsNeutral M a ∧ IsNeutral M b
def Rigid (t : ℕ) := ∀ a b, Hi M t a → Hi M t b → C M t a b → Same M t a b
def Hist (t : ℕ) := ∀ j < t, Rigid M j
variable {M}
lemma C.refl (t : ℕ) (a : V) : C M t a a := Relation.EqvGen.refl _
lemma C.symm {t : ℕ} {a b : V} (h : C M t a b) : C M t b a := Relation.EqvGen.symm _ _ h
lemma C.trans {t : ℕ} {a b c : V} (h : C M t a b) (g : C M t b c) : C M t a c :=
  Relation.EqvGen.trans _ _ _ h g
lemma C.rel {t : ℕ} {a b : V} (ha : G.Adj a b) (he : edgeTenacity M a b ≤ t) :
    C M t a b := Relation.EqvGen.rel _ _ ⟨ha,he⟩
lemma C.mono {s t : ℕ} {a b : V} (h : C M s a b) (hst : s ≤ t) : C M t a b := by
  induction h with
  | rel x y h => exact C.rel h.1 (h.2.trans (by exact_mod_cast hst))
  | refl _ => exact C.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def cut (t : ℕ) (e : ℕ∞) := (min (t:ℕ∞) e).toNat
lemma cut_cast (t : ℕ) (e : ℕ∞) : (cut t e:ℕ∞) = min (t:ℕ∞) e :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _))
lemma cut_le (t : ℕ) (e : ℕ∞) : cut t e ≤ t := by
  exact_mod_cast (show (cut t e:ℕ∞) ≤ t by rw [cut_cast];exact min_le_left _ _)
lemma cut_finite {t : ℕ} {e : ℕ∞} (he : e ≤ t) : (cut t e:ℕ∞) = e := by
  rw [cut_cast,min_eq_right he]

variable (M)
def D (t : ℕ) (v : V) :=
  min (cut t (evenLevel M v)) (max ((t+1)/2) (t - cut t (oddLevel M v)))

lemma D_le (t : ℕ) (v : V) : (D M t v : ℕ∞) ≤ evenLevel M v := by
  have h : D M t v ≤ cut t (evenLevel M v) := min_le_left _ _
  apply le_trans (by exact_mod_cast h : (D M t v:ℕ∞) ≤ (cut t (evenLevel M v):ℕ∞))
  rw [cut_cast]; exact min_le_right _ _

lemma D_t (t : ℕ) (v : V) : D M t v ≤ t :=
  le_trans (min_le_left _ _) (cut_le t _)

lemma D_exact {v : V} {t : ℕ} (h : tenacity M v ≤ t) : (D M t v : ℕ∞) = evenLevel M v := by
  unfold tenacity at h
  have a := cut_finite (le_trans le_self_add h)
  have b := cut_finite (le_trans le_add_self h)
  unfold D
  rw [← a,← b] at h
  norm_cast at h
  rw [min_eq_left (by omega)]
  exact a

lemma D_small {v : V} {t : ℕ} (h : evenLevel M v ≤ ((t+1)/2:ℕ)) :
    (D M t v : ℕ∞) = evenLevel M v := by
  have ha := cut_finite (h.trans (show (((t+1)/2:ℕ):ℕ∞) ≤ t by exact_mod_cast (show (t+1)/2 ≤ t by omega)))
  have hb : cut t (evenLevel M v) ≤ (t+1)/2 := by
    exact_mod_cast (show (cut t (evenLevel M v) : ℕ∞) ≤ ((t+1)/2:ℕ) by rwa [ha])
  rw [D,min_eq_left (hb.trans (le_max_left _ _)),ha]

lemma cut_add (t : ℕ) (e o : ℕ∞) :
    cut t (e+o) = min t (cut t e + cut t o) := by
  have h (a b : ℕ) : cut a b = min a b := by
    rcases le_total a b with hab|hab
    · simp [cut,min_eq_left hab,min_eq_left (by exact_mod_cast hab : (a:ℕ∞) ≤ b)]
    · simp [cut,min_eq_right hab,min_eq_right (by exact_mod_cast hab : (b:ℕ∞) ≤ a)]
  cases e <;> cases o <;> simp only [top_add,add_top,←Nat.cast_add,h,show cut t ⊤ = t by simp [cut]] <;> omega
lemma cut_one {t : ℕ} (ht : Odd t) : cut t 1 = 1 := by
  have h : 1 ≤ t := by obtain ⟨i,hi⟩ := ht; omega
  simp [cut, min_eq_right (by exact_mod_cast h : (1 : ℕ∞) ≤ t)]
lemma D_match (hM : M.IsMatching) {a b : V} (h : s(a,b) ∈ M.edgeSet)
    {t : ℕ} (ht : Odd t) :
    D M t a + D M t b = cut t (tenacity M a) + 1 := by
  unfold D tenacity
  rw [meq M hM h, meq M hM (swapped M h), cut_add,cut_add,cut_add,cut_one ht]
  simp only [cut_add,cut_one ht]
  have hi := cut_le t (oddLevel M a)
  have hj := cut_le t (oddLevel M b)
  obtain ⟨i,hi'⟩ := ht
  omega

lemma odds {a b : V} (h : G.Adj a b) (hu : s(a,b) ∉ M.edgeSet) {t : ℕ} (ht : Odd t) :
    min (cut t (evenLevel M a)) (cut t (oddLevel M a)) ≤ cut t (evenLevel M b) + 1 := by
  have ha := odd_bound M h hu
  have he : cut t (min (evenLevel M a) (oddLevel M a)) ≤ cut t (evenLevel M b+1) := by
    exact_mod_cast (show (cut t (min (evenLevel M a) (oddLevel M a)):ℕ∞) ≤
      (cut t (evenLevel M b+1):ℕ∞) by rw [cut_cast,cut_cast]; exact min_le_min_left _ ha)
  rw [cut_add,cut_one ht] at he
  have hi : cut t (min (evenLevel M a) (oddLevel M a)) =
      min (cut t (evenLevel M a)) (cut t (oddLevel M a)) := by
    rcases le_total (evenLevel M a) (oddLevel M a) with h|h
    · have : cut t (evenLevel M a) ≤ cut t (oddLevel M a) := by
        apply ENat.natCast_le_natCast.mp; rw [cut_cast,cut_cast];exact min_le_min_left _ h
      rw [min_eq_left h,min_eq_left this]
    · have : cut t (oddLevel M a) ≤ cut t (evenLevel M a) := by
        apply ENat.natCast_le_natCast.mp; rw [cut_cast,cut_cast];exact min_le_min_left _ h
      rw [min_eq_right h,min_eq_right this]
  rw [hi] at he; exact he.trans (min_le_right _ _)

lemma D_weak {a b : V} (h : G.Adj a b) (hu : s(a,b) ∉ M.edgeSet) {t : ℕ} (ht : Odd t) :
    cut t (edgeTenacity M a b) ≤ D M t a + D M t b + 1 ∧
    (edgeTenacity M a b ≤ t →
       (D M t a : ℕ∞) = evenLevel M a ∧ (D M t b : ℕ∞) = evenLevel M b) := by
  have ha := odds M h hu ht
  have hb := odds M h.symm (by rwa [Sym2.eq_swap]) ht
  unfold D edgeTenacity
  rw [if_neg hu,cut_add,cut_add,cut_one ht]
  constructor
  · omega
  · intro he
    have he' := cut_finite he
    rw [cut_add,cut_add,cut_one ht] at he'
    have ha' := cut_finite (le_trans le_self_add (le_trans le_self_add he))
    have hb' := cut_finite (le_trans le_add_self (le_trans le_self_add he))
    rw [← ha',← hb'] at he'
    norm_cast at he'
    rw [min_eq_left (by omega),min_eq_left (by omega)]
    exact ⟨ha',hb'⟩

def Chain (n : ℕ) (x : ℕ → V) :=
  (∀ i < n, G.Adj (x i) (x (i+1))) ∧
  (∀ i j, i ≤ n → j ≤ n → x i = x j → i = j) ∧
  ∀ i < n, s(x i,x (i+1)) ∈ M.edgeSet ↔ i%2 = 1

def Seen (x : ℕ → V) (i r : ℕ) :=
  ∃ j ≤ i, Hi M r (x j) ∧ C M r (x j) (x i)
def L (x : ℕ → V) (i r : ℕ) : ℕ :=
  if Seen M x i r then 0 else 1
def R (x : ℕ → V) (i r : ℕ) : ℕ :=
  if ¬Hi M r (x i) ∧ Seen M x i r then 1 else 0
def A (t : ℕ) (x : ℕ → V) (i : ℕ) := ∑ r ∈ Finset.range t, L M x i r
def B (t : ℕ) (x : ℕ → V) (i : ℕ) := ∑ r ∈ Finset.range t, R M x i r
def pot (t : ℕ) (x : ℕ → V) (i : ℕ) : ℤ :=
  if i%2=0 then (D M t (x i):ℤ) + A M t x i else (t:ℤ) - D M t (x i) - B M t x i

lemma deficit (t : ℕ) (e : ℕ∞) :
    (∑ i ∈ Finset.range t, if e ≤ i then 1 else 0) + cut t e = t := by
  induction t with
  | zero => simp [cut]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    by_cases h : e ≤ t
    · have h1 := cut_finite h
      have he : cut t e = cut (t+1) e := by
        apply ENat.natCast_inj.mp
        rw [h1,cut_finite (h.trans (by simp))]
      rw [if_pos h]; omega
    · have he : ((t+1:ℕ):ℕ∞) ≤ e := by
        cases e; exact le_top; norm_cast at *; omega
      have he' : cut (t+1) e = t+1 := by unfold cut; rw [min_eq_left he];simp
      have he'' : cut t e = t := by simp [cut,min_eq_left (not_le.mp h).le]
      rw [if_neg h]; omega

lemma hi_L {x : ℕ → V} {i r : ℕ} (h : Hi M r (x i)) : L M x i r = 0 :=
  if_pos ⟨i,le_rfl,h,C.refl _ _⟩
lemma hi_R {x : ℕ → V} {i r : ℕ} (h : Hi M r (x i)) : R M x i r = 0 :=
  if_neg (fun a => a.1 h)

lemma Chain.of_APath {n : ℕ} {x : ℕ → V} (h : APath M n x) : Chain M n x := ⟨h.1,h.2.1,h.2.2.2⟩

lemma mat_step (hM : M.IsMatching) {n : ℕ} {x : ℕ → V} (hx : Chain M n x)
    {i : ℕ} (hi : i < n) (hm : i%2=1) (r : ℕ) :
    L M x (i+1) r + R M x i r = if tenacity M (x i) ≤ r then 1 else 0 := by
  have hw := (hx.2.2 i hi).mpr hm
  obtain ⟨ha,hb⟩ := teq M hM hw
  by_cases h : tenacity M (x i) ≤ r
  · have hc := C.rel (hx.1 i hi) (ha ▸ h : edgeTenacity M (x i) (x (i+1)) ≤ r)
    have hn : ¬Hi M r (x i) := not_or.mpr ⟨notfree M hw,not_lt.mpr h⟩
    have hn' : ¬Hi M r (x (i+1)) := not_or.mpr ⟨notfree M (swapped M hw),not_lt.mpr (by rw [hb,←ha];exact h)⟩
    have hv : Seen M x (i+1) r ↔ Seen M x i r := by
      constructor
      · rintro ⟨j,hj,hg,hs⟩
        have : j ≠ i+1 := by rintro rfl; exact hn' hg
        exact ⟨j,by omega,hg,hs.trans hc.symm⟩
      · rintro ⟨j,hj,hg,hs⟩
        exact ⟨j,by omega,hg,hs.trans hc⟩
    simp only [if_pos h,L,R,hv,hn,not_false_eq_true,true_and]
    split <;> rfl
  · have hn : Hi M r (x i) := Or.inr (not_le.mp h)
    have hn' : Hi M r (x (i+1)) := Or.inr (by rw [hb,←ha];exact not_le.mp h)
    rw [hi_L M hn',hi_R M hn,if_neg h]

def Proper (n : ℕ) (x : ℕ → V) := ∀ i, 0 < i → i ≤ n → ¬ IsNeutral M (x i)
lemma proper {n : ℕ} {x : ℕ → V} (hx : Chain M n x)
    (he : n%2 = 0 ∨ ¬ IsNeutral M (x n)) : Proper M n x := by
  intro i hi hin
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · have hm := (hx.2.2 (i-1) (by omega)).mpr (by omega)
    rw [Nat.sub_add_cancel hi] at hm
    exact notfree M (swapped M hm)
  · rcases hin.eq_or_lt with rfl|h'
    · exact he.resolve_left (by omega)
    · exact notfree M ((hx.2.2 i h').mpr h)

lemma weak_step {n : ℕ} {x : ℕ → V} (hx : Chain M n x) (hp : Proper M n x)
    {i : ℕ} (hi : i < n) {r : ℕ} (hr : Rigid M r) :
    (if edgeTenacity M (x i) (x (i+1)) ≤ r then 1 else 0) ≤ L M x i r + R M x (i+1) r := by
  split
  next h =>
    by_cases hs : Seen M x i r
    · obtain ⟨j,hj,hg,hc⟩ := hs
      have ht := hc.trans (C.rel (hx.1 i hi) h)
      have hn : ¬Hi M r (x (i+1)) := by
        intro hf
        rcases hr _ _ hg hf ht with he|he
        · have := hx.2.1 j (i+1) (by omega) hi he
          omega
        · exact hp _ (by omega) hi he.2.2
      have hl : Seen M x (i+1) r := ⟨j,by omega,hg,ht⟩
      simp [R,hn,hl]
    · simp [L,hs]
  · exact Nat.zero_le _

def Tight (t n : ℕ) (x : ℕ → V) := ∀ i ≤ n, pot M t x i = i

lemma step (hM : M.IsMatching) {t : ℕ} (ht : Odd t) (hh : Hist M t)
    {n : ℕ} {x : ℕ → V} (hx : Chain M n x) (hp : Proper M n x)
    {i : ℕ} (hi : i < n) :
    pot M t x (i+1) ≤ pot M t x i + 1 ∧
    (pot M t x (i+1) = pot M t x i + 1 → i%2=0 →
      D M t (x i) + D M t (x (i+1)) + 1 = cut t (edgeTenacity M (x i) (x (i+1))) ∧
      ∀ r < t, L M x i r + R M x (i+1) r = if edgeTenacity M (x i) (x (i+1)) ≤ r then 1 else 0) := by
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · let e := edgeTenacity M (x i) (x (i+1))
    have h1 : ∀ r ∈ Finset.range t, (if e ≤ r then 1 else 0) ≤ L M x i r + R M x (i+1) r :=
      fun r hr => weak_step M hx hp hi (hh r (Finset.mem_range.mp hr))
    have h2 : (∑ r ∈ Finset.range t, if e ≤ r then 1 else 0) ≤ A M t x i + B M t x (i+1) := by
      rw [A,B,←Finset.sum_add_distrib]
      exact Finset.sum_le_sum h1
    have h3 := (D_weak M (hx.1 i hi) (fun hh => by have := (hx.2.2 i hi).mp hh;omega) ht).1
    have h4 := deficit t e
    change cut t e ≤ _ at h3
    simp only [pot,if_pos h,if_neg (show ¬ (i+1)%2=0 by omega)]
    constructor
    · omega
    intro he _
    refine ⟨by change _ = cut t e; omega,?_⟩
    have hi' : A M t x i + B M t x (i+1) = (∑ r ∈ Finset.range t, if e ≤ r then 1 else 0) := by omega
    rw [A,B,← Finset.sum_add_distrib] at hi'
    exact fun r hr => ((Finset.sum_eq_sum_iff_of_le h1).mp hi'.symm r (Finset.mem_range.mpr hr)).symm
  · have hd := D_match M hM ((hx.2.2 i hi).mpr h) ht
    have h1 := deficit t (tenacity M (x i))
    have h2 : A M t x (i+1) + B M t x i = (∑ r ∈ Finset.range t, if tenacity M (x i) ≤ r then 1 else 0) := by
      rw [A,B,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => mat_step M hM hx hi h r
    refine ⟨?_,fun _ he => by omega⟩
    simp only [pot,if_pos (show (i+1)%2=0 by omega),if_neg (show ¬ i%2=0 by omega)]
    omega

lemma ab0 {t : ℕ} {x : ℕ → V} {i : ℕ}
    (h : ∀ r < t, Hi M r (x i)) : A M t x i = 0 ∧ B M t x i = 0 := by
  exact ⟨Finset.sum_eq_zero fun r hr => hi_L M (h r (Finset.mem_range.mp hr)),
         Finset.sum_eq_zero fun r hr => hi_R M (h r (Finset.mem_range.mp hr))⟩

lemma slope (hM : M.IsMatching) {t : ℕ} (ht : Odd t) (hh : Hist M t)
    {n : ℕ} {x : ℕ → V} (hx : Chain M n x) (hp : Proper M n x)
    {i j : ℕ} (ij : i ≤ j) (hj : j ≤ n) :
    pot M t x j - j ≤ pot M t x i - i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    specialize ih (by omega)
    have h := (step M hM ht hh hx hp (show j<n by omega)).1
    omega

lemma tight_of (hM : M.IsMatching) {t : ℕ} (ht : Odd t) (hh : Hist M t)
    {n : ℕ} {x : ℕ → V} (hx : APath M n x) (hp : Proper M n x)
    (h : (n:ℤ) ≤ pot M t x n) : Tight M t n x := by
  have h0 : pot M t x 0 = 0 := by
    have h1 := D_le M t (x 0)
    rw [un_zero M hx.2.2.1] at h1
    have h2 : D M t (x 0) = 0 := by simpa using h1
    simp [pot,h2,(ab0 M (x := x) (i:=0) (t:=t) (fun _ _ => Or.inl hx.2.2.1)).1]
  intro i hi
  have hch := Chain.of_APath M hx
  have ha := slope M hM ht hh hch hp (Nat.zero_le i) hi
  have hb := slope M hM ht hh hch hp hi le_rfl
  omega

structure Short (t n : ℕ) (x : ℕ → V) : Prop where
  matching : M.IsMatching
  odd : Odd t
  hist : Hist M t
  path : APath M n x
  proper : Proper M n x
  tight : Tight M t n x

lemma short_even (hM : M.IsMatching) {t : ℕ} (ht : Odd t) (hh : Hist M t)
    {n : ℕ} {x : ℕ → V} (hx : APath M n x) (he : n%2=0)
    (hd : D M t (x n) = n) : Short M t n x := by
  have hp := proper M (Chain.of_APath M hx) (Or.inl he)
  exact ⟨hM,ht,hh,hx,hp,tight_of M hM ht hh hx hp (by simp [pot,he,hd])⟩

lemma short_level (hM : M.IsMatching) {t : ℕ} (ht : Odd t) (hh : Hist M t)
    {n : ℕ} {x : ℕ → V} (hx : APath M n x)
    (he : lv M (x n) n = n) (hten : tenacity M (x n) = t) (hm : ¬IsNeutral M (x n)) :
    Short M t n x := by
  have hd := D_exact M hten.le
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [lv_even M _ h] at he
    exact short_even M hM ht hh hx h (ENat.natCast_inj.mp (hd.trans he))
  have hp := proper M (Chain.of_APath M hx) (Or.inr hm)
  refine ⟨hM,ht,hh,hx,hp,tight_of M hM ht hh hx hp ?_⟩
  have hh' : ∀ r < t, Hi M r (x n) :=
    fun r hr => Or.inr (by rw [hten]; exact_mod_cast hr)
  rw [lv_odd M _ h] at he
  unfold tenacity at hten
  rw [←hd,he] at hten
  norm_cast at hten
  rw [pot,if_neg (by omega),(ab0 M hh').2]
  omega

variable {M} {t n m : ℕ} {x y : ℕ → V}

lemma Short.weak (h : Short M t n x) {i : ℕ} (hi : i < n) (he : i%2=0) :
    D M t (x i) + D M t (x (i+1)) + 1 = cut t (edgeTenacity M (x i) (x (i+1))) ∧
    ∀ r < t, L M x i r + R M x (i+1) r = if edgeTenacity M (x i) (x (i+1)) ≤ r then 1 else 0 := by
  exact (step M h.matching h.odd h.hist (Chain.of_APath M h.path) h.proper hi).2
    (by rw [h.tight _ hi,h.tight _ hi.le];simp) he

lemma Hi.mono {a : V} {s : ℕ} (h : Hi M t a) (hs : s ≤ t) : Hi M s a :=
  h.imp_right fun h' => lt_of_le_of_lt (by exact_mod_cast hs) h'

lemma Short.seen {i r : ℕ} (h : Short M t n x) (hi : i ≤ n) (hr : r<t) (he : i%2=0)
    (hd : D M t (x i) = i) : Seen M x i r := by
  have ha := h.tight i hi
  rw [pot,if_pos he,hd] at ha
  have hz : A M t x i = 0 := by omega
  have hl := Finset.single_le_sum (f := L M x i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  change L M x i r ≤ A M t x i at hl
  by_contra hn
  rw [L,if_neg hn] at hl;omega

def Full (M : G.Subgraph) (t n : ℕ) (x : ℕ → V) :=
  Short M t n x ∧ ∀ r < t, Seen M x n r

lemma Full.mk_even (h : Short M t n x) (he : n%2=0) (hd : D M t (x n) = n) :
    Full M t n x := ⟨h, fun _ hr => h.seen le_rfl hr he hd⟩
lemma Full.mk_hi (h : Short M t n x) (hn : (t:ℕ∞) ≤ tenacity M (x n)) :
    Full M t n x := ⟨h,fun r hr => ⟨n,le_rfl,Or.inr (lt_of_lt_of_le (by exact_mod_cast hr) hn),C.refl _ _⟩⟩

lemma Short.unique (h : Short M t n x) {i j r : ℕ} (hr : r<t)
    (hi : i ≤ n) (hj : j ≤ n) (ha : Hi M r (x i)) (hb : Hi M r (x j)) (hc : C M r (x i) (x j)) :
    i = j := by
  rcases h.hist r hr _ _ ha hb hc with he|he
  · exact h.path.2.1 _ _ hi hj he
  · obtain ⟨_,h1,h2⟩ := he
    have hi' : i = 0 := Nat.eq_zero_of_not_pos (fun h' => h.proper i h' hi h1)
    have hj' : j = 0 := Nat.eq_zero_of_not_pos (fun h' => h.proper j h' hj h2)
    omega

lemma Short.back (h : Short M t n x) {r i : ℕ} (hr : r<t)
    (hi : i ≤ n) (hn : ¬Hi M r (x i)) (hs : Seen M x i r) :
    ∃ j < i, Hi M r (x j) ∧ j%2=0 ∧ C M r (x i) (x j) ∧
      (∀ k, j < k → k ≤ i → ¬Hi M r (x k)) ∧
      ∀ k, j ≤ k → k < i → edgeTenacity M (x k) (x (k+1))  ≤  r := by
  induction i with
  | zero => exact absurd (Or.inl h.path.2.2.1) hn
  | succ i ih =>
    have he : edgeTenacity M (x i) (x (i+1)) ≤ r := by
      rcases Nat.mod_two_eq_zero_or_one i with hp|hp
      · have h1 := (h.weak hi hp).2 r hr
        rw [R,if_pos ⟨hn,hs⟩] at h1
        split at h1 <;> first | assumption | omega
      · rw [←(teq M h.matching ((h.path.2.2.2 i hi).mpr hp)).2]
        exact not_lt.mp (fun h => hn (Or.inr h))
    have hc := C.rel (h.path.1 i hi) he
    by_cases hi' : Hi M r (x i)
    · have hp : i%2=0 := by
        by_contra h'
        have hw := (h.path.2.2.2 i hi).mpr (by omega)
        exact (not_lt.mpr ((teq M h.matching hw).1.trans_le he)) (hi'.resolve_left (notfree M hw))
      exact ⟨i,by omega,hi',hp,hc.symm,by intro k a b;rw [show k=i+1 by omega];exact hn,
        by intro k a b;rw [show k=i by omega];exact he⟩
    have hs' : Seen M x i r := by
      obtain ⟨j,hj,hg,hj'⟩ := hs
      have : j ≠ i+1 := by rintro rfl;exact hn hg
      exact ⟨j,by omega,hg,hj'.trans hc.symm⟩
    obtain ⟨j,hj,hg,hp,hc',hn',he'⟩ := ih (by omega) hi' hs'
    refine ⟨j,by omega,hg,hp,hc.symm.trans hc',?_,?_⟩
    · intro k a b; rcases b.eq_or_lt with rfl|h'; exact hn; exact hn' k a (by omega)
    · intro k a b; rcases (show k ≤ i by omega).eq_or_lt with rfl|h'; exact he; exact he' k a h'

lemma Full.forward (h : Full M t n x) {r i : ℕ} (hr : r<t)
    (hi : i ≤ n) (hs : ¬Seen M x i r) :
    ∃ j, i < j ∧ j ≤ n ∧ Hi M r (x j) ∧ j%2=1 ∧ C M r (x i) (x j) ∧
      (∀ k, i≤k → k<j → ¬Hi M r (x k)) ∧
      ∀ k, i≤k → k<j → edgeTenacity M (x k) (x (k+1)) ≤ r := by
  induction hi using Nat.decreasingInduction with
  | self => exact absurd (h.2 r hr) hs
  | of_succ i hi ih =>
    have hn : ¬Hi M r (x i) := fun hg => hs ⟨i,le_rfl,hg,C.refl _ _⟩
    have he : edgeTenacity M (x i) (x (i+1)) ≤ r := by
      rcases Nat.mod_two_eq_zero_or_one i with hp|hp
      · have h1 := (h.1.weak hi hp).2 r hr
        rw [L,if_neg hs] at h1
        split at h1 <;> first | assumption | omega
      · rw [←(teq M h.1.matching ((h.1.path.2.2.2 i hi).mpr hp)).1]
        exact not_lt.mp (fun h => hn (Or.inr h))
    have hc := C.rel (h.1.path.1 i hi) he
    by_cases hi' : Hi M r (x (i+1))
    · have hp : (i+1)%2=1 := by
        by_contra h'
        have hw := (h.1.path.2.2.2 i hi).mpr (by omega)
        exact (not_lt.mpr ((teq M h.1.matching hw).2.trans_le he)) (hi'.resolve_left (notfree M (swapped M hw)))
      exact ⟨i+1,by omega,hi,hi',hp,hc,by intro k a b;rw [show k=i by omega];exact hn,
        by intro k a b;rw [show k=i by omega];exact he⟩
    have hs' : ¬Seen M x (i+1) r := by
      rintro ⟨j,hj,hg,hj'⟩
      have : j ≠ i+1 := by rintro rfl;exact hi' hg
      exact hs ⟨j,by omega,hg,hj'.trans hc.symm⟩
    obtain ⟨j,hj,hj',hg,hp,hc',hn',he'⟩ := ih hs'
    refine ⟨j,by omega,hj',hg,hp,hc.trans hc',?_,?_⟩
    · intro k a b; rcases a.eq_or_lt with rfl|h'; exact hn; exact hn' k h' b
    · intro k a b; rcases a.eq_or_lt with rfl|h'; exact he; exact he' k h' b

lemma Short.high {i : ℕ} (h : Short M t n x) (hi : i ≤ n)
    (hg : Hi M (t-1) (x i)) : lv M (x i) i = i := by
  have hl := lv_le M (h.path.prefix hi) rfl
  have hp := h.tight i hi
  obtain ⟨ha,hb⟩ := ab0 M (t:=t) (x:=x) (i:=i) fun r hr => hg.mono (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with he|he
  · rw [pot,if_pos he,ha] at hp
    rw [lv_even M _ he] at hl ⊢
    have hd := D_le M t (x i); rw [show D M t (x i) = i by omega] at hd
    exact le_antisymm hl hd
  · rw [pot,if_neg (by omega),hb] at hp
    rw [lv_odd M _ he] at hl ⊢
    have ho := cut_finite (hl.trans (show (i:ℕ∞) ≤ t from ENat.natCast_le_natCast.mpr (by omega)))
    have h1 := hg.resolve_left (h.proper i (by omega) hi)
    have ht := h.odd
    obtain ⟨m,hm⟩ := ht
    have h2 : ((t:ℕ):ℕ∞) ≤ tenacity M (x i) := by
      cases hu : tenacity M (x i)
      · exact le_top
      · rw [hu] at h1; norm_cast at *; omega
    have h3 : cut t (tenacity M (x i)) = t := by simp [cut,min_eq_left h2]
    rw [tenacity,cut_add] at h3
    rw [←ho] at hl ⊢
    norm_cast at hl ⊢
    unfold D at hp
    omega

lemma C.connected {r i j : ℕ} (hi : i ≤ j) (hj : j ≤ n)
    (hx : APath M n x) (h : ∀ k, i ≤ k → k < j → edgeTenacity M (x k) (x (k+1)) ≤ r) :
    C M r (x i) (x j) := by
  induction j, hi using Nat.le_induction with
  | base => exact C.refl _ _
  | succ j hij ih =>
    exact (ih (by omega) (fun k hk hk' => h k hk (by omega))).trans
      (C.rel (hx.1 j hj) (h j hij (by omega)))

def Last (M : G.Subgraph) (t n : ℕ) (x : ℕ → V) (a : ℕ) :=
  a ≤ n ∧ Hi M t (x a) ∧ ∀ j, a < j → j ≤ n → ¬ Hi M t (x j)
lemma last_ex (t : ℕ) (hx : APath M n x) : ∃ a, Last M t n x a := by
  exact exists_greatest (fun i => Hi M t (x i)) (Nat.zero_le n) (Or.inl hx.2.2.1)
lemma Last.prefix {i j : ℕ} (h : Last M t n x i) (hi : i ≤ j) (hj : j ≤ n) :
    Last M t j x i := ⟨hi,h.2.1,fun _ h1 h2 => h.2.2 _ h1 (h2.trans hj)⟩

lemma Full.proj (h : Full M t n x) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    (hg : Hi M (t-1) (x i)) :
    ∃ j, i ≤ j ∧ j ≤ n ∧ Hi M (t-1) (x j) ∧ C M (t-1) (x k) (x j) ∧
      (j ≤ k ∨ j%2=1) := by
  have ht : t-1<t := by obtain ⟨m,hm⟩ := h.1.odd; omega
  by_cases hn : Hi M (t-1) (x k)
  · exact ⟨k,hi,hk,hn,C.refl _ _,Or.inl le_rfl⟩
  by_cases hs : Seen M x k (t-1)
  · obtain ⟨j,hj,hg',he,hc,hmid,_⟩ := h.1.back ht hk hn hs
    exact ⟨j,le_of_not_gt (fun h' => (hmid i h' hi) hg),by omega,hg',hc,Or.inl hj.le⟩
  · obtain ⟨j,hj,hj',hg',he,hc,_⟩ := h.forward ht hk hs
    exact ⟨j,by omega,hj',hg',hc,Or.inr he⟩

def Pair (M : G.Subgraph) (t n m : ℕ) (x y : ℕ → V) :=
  Full M t n x ∧ Full M t m y ∧
    ((n+m=t ∧ x n = y m ∧ ¬ Hi M t (x n)) ∨
      (n+m+1=t ∧ G.Adj (x n) (y m) ∧ s(x n,y m) ∉ M.edgeSet ∧ n%2=0 ∧ m%2=0))

lemma Pair.swap (h : Pair M t n m x y) : Pair M t m n y x := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with ⟨he,ha,hg⟩ | ⟨he,ha,hu,hx,hy⟩
  · exact Or.inl ⟨by omega,ha.symm,by rwa [←ha]⟩
  · exact Or.inr ⟨by omega,ha.symm,by rwa [Sym2.eq_swap],hy,hx⟩

lemma Pair.sync (h : Pair M t n m x y) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m)
    (hg : Hi M (t-1) (x i)) (he : x i = y j) (hs : i+j<t) : i=j := by
  have hx := h.1.1.high hi hg
  have hy := h.2.1.1.high hj (he ▸ hg)
  rw [←he] at hy
  by_cases hp : i%2=j%2
  · rw [lv_congr M _ hp,hy] at hx; exact_mod_cast hx.symm
  have ht := ten_lv M (x i) i
  rw [hx,lv_congr M _ (show (i+1)%2=j%2 by omega),hy] at ht
  rcases hg with hn|hn
  · have hi0 : i=0 := Nat.eq_zero_of_not_pos fun hh => h.1.1.proper i hh hi hn
    have hj0 : j=0 := Nat.eq_zero_of_not_pos fun hh => h.2.1.1.proper j hh hj (he ▸ hn)
    omega
  · rw [ht,←Nat.cast_add] at hn
    norm_cast at hn; omega

lemma Pair.common (h : Pair M t n m x y) {a k l : ℕ} (ha : Hi M t (x a))
    (hh : ¬ (lm M ≤ t ∧ IsNeutral M (x a))) (hak : a ≤ k) (hk : k ≤ n) (hl : l ≤ m)
    (he : x k = y l) (hs : k+l<t) :
    ∃ i, a ≤ i ∧ i ≤ n ∧ i ≤ m ∧ i+i<t ∧ x i = y i ∧ Hi M (t-1) (x i) := by
  obtain ⟨i,hai,hi,hg,hc,hx⟩ := h.1.proj hak hk (ha.mono (by omega))
  obtain ⟨j,_,hj,hg',hc',hy⟩ := h.2.1.proj (Nat.zero_le _) hl (Or.inl h.2.1.1.path.2.2.1)
  have ht := h.1.1.odd
  have hlt : t-1<t := by obtain ⟨u,hu⟩ := ht; omega
  rw [←he] at hc'
  have ee : x i = y j := by
    rcases h.1.1.hist _ hlt _ _ hg hg' (hc.symm.trans hc') with eq|⟨h1,h2,h3⟩
    · exact eq
    have hi0 : i=0 := Nat.eq_zero_of_not_pos fun hh => h.1.1.proper i hh hi h2
    rw [show a=i by omega] at hh
    exact (hh ⟨h1.trans (by simp),h2⟩).elim
  have hs' : i+j<t := by
    obtain ⟨u,hu⟩ := ht
    rcases h.2.2 with ⟨h1,h2,_⟩|⟨h1,_⟩
    · by_contra hn
      have hin : i=n := by omega
      have hjm : j=m := by omega
      have hk' : k≠n := by
        intro hkn;rw [hkn,h2] at he
        have := h.2.1.1.path.2.1 m l le_rfl hl he; omega
      have hl' : l≠m := by
        intro hlm;rw [hlm,←h2] at he
        exact hk' (h.1.1.path.2.1 _ _ hk le_rfl he)
      omega
    · omega
  have heq := h.sync hi hj hg ee hs'
  subst j; exact ⟨i,hai,hi,hj,hs',ee,hg⟩

lemma Pair.meet (h : Pair M t n m x y) {a : ℕ} (han : a ≤ n)
    (ha : Hi M t (x a)) (hh : ¬ (lm M ≤ t ∧ IsNeutral M (x a))) :
    ∃ i, a ≤ i ∧ i ≤ n ∧ i ≤ m ∧ i+i<t ∧ x i = y i ∧ Hi M (t-1) (x i) := by
  by_contra hnone
  have havoid : ∀ l ≤ m, ∀ k, a ≤ k → k ≤ n → k+l<t → y l ≠ x k :=
    fun l hl k hak hk hs he => hnone (h.common ha hh hak hk hl he.symm hs)
  obtain ⟨u,hu⟩ := h.1.1.odd
  have hback : ∃ z, APath M (t-a) z ∧ z (t-a) = x a := by
    rcases h.2.2 with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4,h5⟩
    · obtain ⟨z,hz,hz',_⟩ := splice_bwd M h.1.1.path h.2.1.1.path le_rfl han le_rfl h2.symm
        (by omega) (fun l hl k hak hk => havoid l hl.le k hak hk (by omega))
      rw [show t-a=m+(n-a) by omega]
      exact ⟨z,hz,hz'⟩
    · obtain ⟨w,hw,hw',hw''⟩ := extend_seq M h.2.1.1.path h2.symm
        (by rw [Sym2.eq_swap];exact iff_of_false h3 (by omega))
        (fun l hl => havoid l hl n han le_rfl (by omega))
      obtain ⟨z,hz,hz',_⟩ := splice_bwd M h.1.1.path hw le_rfl han le_rfl hw'
        (by omega) (fun l hl k hak hk => (hw'' l (by omega)) ▸ havoid l (by omega) k hak hk (by omega))
      rw [show t-a=m+1+(n-a) by omega]
      exact ⟨z,hz,hz'⟩
  obtain ⟨z,hz,hz'⟩ := hback
  have ht : n ≤ t := by rcases h.2.2 with ⟨h1,_⟩|⟨h1,_⟩ <;> omega
  rcases ha with hf|hg
  · have ha0 : a=0 := Nat.eq_zero_of_not_pos fun h' => h.1.1.proper a h' han hf
    subst a
    rw [Nat.sub_zero] at hz hz'
    exact hh ⟨lm_le M hz (by omega) (by rwa [hz']),hf⟩
  have hl := lv_le M hz (k:=a+1) (by omega)
  rw [hz'] at hl
  apply (not_le.mpr hg)
  rw [ten_lv M (x a) a]
  have hu' := add_le_add (lv_le M (h.1.1.path.prefix han) rfl) hl
  rw [←Nat.cast_add, Nat.add_sub_of_le (by omega)] at hu'
  exact hu'

lemma Same.symm {a b : V} (h : Same M t a b) : Same M t b a :=
  h.elim (fun he => Or.inl he.symm) fun h' => Or.inr ⟨h'.1,h'.2.2,h'.2.1⟩
lemma Same.trans {a b c : V} (h : Same M t a b) (g : Same M t b c) : Same M t a c := by
  rcases h with rfl|h
  · exact g
  rcases g with rfl|g
  · exact Or.inr h
  exact Or.inr ⟨h.1,h.2.1,g.2.2⟩

lemma Pair.compare (h : Pair M t n m x y) {a b : ℕ} (ha : Last M t n x a) (hb : Last M t m y b)
    (hrec : ∀ i, i ≤ n → i ≤ m → i+i<t → x i = y i → tenacity M (x i) = t →
      Last M t i x a → Last M t i y b → Same M t (x a) (y b)) :
    Same M t (x a) (y b) := by
  have hclaim : ∃ i, a ≤ i ∧ b ≤ i ∧ i ≤ n ∧ i ≤ m ∧ i+i<t ∧ x i = y i ∧ Hi M (t-1) (x i) ∨
      Same M t (x a) (y b) := by
    by_cases h1 : lm M ≤ t ∧ IsNeutral M (x a)
    · by_cases h2 : lm M ≤ t ∧ IsNeutral M (y b)
      · exact ⟨0,Or.inr (Or.inr ⟨h1.1,h1.2,h2.2⟩)⟩
      obtain ⟨i,hi,hj,hk,ht,he,hg⟩ := h.swap.meet hb.1 hb.2.1 h2
      have ha0 : a=0 := Nat.eq_zero_of_not_pos fun hp => h.1.1.proper a hp ha.1 h1.2
      exact ⟨i,Or.inl ⟨by omega,hi,hk,hj,ht,he.symm,he ▸ hg⟩⟩
    rcases le_or_gt b a with hle|hlt
    · obtain ⟨i,hi,hj,hk,ht,he,hg⟩ := h.meet ha.1 ha.2.1 h1
      exact ⟨i,Or.inl ⟨hi,by omega,hj,hk,ht,he,hg⟩⟩
    have h2 : ¬ (lm M ≤ t ∧ IsNeutral M (y b)) :=
      fun h' => h.2.1.1.proper b (by omega) hb.1 h'.2
    obtain ⟨i,hi,hj,hk,ht,he,hg⟩ := h.swap.meet hb.1 hb.2.1 h2
    exact ⟨i,Or.inl ⟨by omega,hi,hk,hj,ht,he.symm,he ▸ hg⟩⟩
  obtain ⟨i,⟨hai,hbi,hin,him,ht,he,hg⟩|hd⟩ := hclaim
  · by_cases h' : Hi M t (x i)
    · have h1 := le_of_not_gt (fun hlt => ha.2.2 i hlt hin h')
      have h2 := le_of_not_gt (fun hlt => hb.2.2 i hlt him (he ▸ h'))
      rw [show a=i by omega,show b=i by omega,he]
      exact Or.inl rfl
    apply hrec i hin him ht he _ (ha.prefix hai hin) (hb.prefix hbi him)
    have hh := hg.resolve_left (fun hf => h' (Or.inl hf))
    have hu := not_lt.mp (fun hgt => h' (Or.inr hgt))
    cases ht' : tenacity M (x i) <;> rw [ht'] at hh hu
    · simp at hu
    · norm_cast at *;omega
  · exact hd

def Level (M : G.Subgraph) (t n : ℕ) (x : ℕ → V) :=
  APath M n x ∧ lv M (x n) n = n ∧ tenacity M (x n) = t ∧ ¬IsNeutral M (x n)

lemma Level.full (h : Level M t n x) (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t) :
    Full M t n x :=
  Full.mk_hi (short_level M hM ht hh h.1 h.2.1 h.2.2.1 h.2.2.2) h.2.2.1.ge

lemma Short.level (h : Short M t n x) {i : ℕ} (hi : i ≤ n) (hten : tenacity M (x i) = t)
    (hf : ¬IsNeutral M (x i)) : Level M t i x := by
  have hlt : t-1<t := by obtain ⟨u,hu⟩ := h.odd;omega
  exact ⟨h.path.prefix hi,h.high hi (Or.inr (by rw [hten];exact_mod_cast hlt)),hten,hf⟩

lemma opposite {a b : ℕ}
    (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    (hx : Level M t n x) (hy : Level M t m y) (he : x n = y m) (hop : n%2 ≠ m%2)
    (ha : Last M t n x a) (hb : Last M t m y b)
    (ih : ∀ i < n, Level M t i x → Level M t i y → x i = y i →
      Last M t i x a → Last M t i y b → Same M t (x a) (y b)) :
    Same M t (x a) (y b) := by
  have hsum := hx.2.2.1
  rw [ten_lv M _ n,hx.2.1,lv_congr M _ (show (n+1)%2=m%2 by omega),he,hy.2.1] at hsum
  norm_cast at hsum
  have hn : ¬ Hi M t (x n) := not_or.mpr ⟨hx.2.2.2,not_lt.mpr hx.2.2.1.le⟩
  have h : Pair M t n m x y :=
    ⟨hx.full hM ht hh,hy.full hM ht hh,Or.inl ⟨hsum,he,hn⟩⟩
  apply h.compare ha hb
  intro i hi hj hk he' hten hai hbi
  have hi' : i < n := by
    rcases hi.eq_or_lt with h'|h'
    · have := hy.1.2.1 m i le_rfl hj (he.symm.trans ((congrArg x h'.symm).trans he'))
      omega
    · exact h'
  by_cases hf : IsNeutral M (x i)
  · have h1 : a=i := le_antisymm hai.1 (le_of_not_gt (fun h' => hai.2.2 i h' le_rfl (Or.inl hf)))
    have h2 : b=i := le_antisymm hbi.1 (le_of_not_gt (fun h' => hbi.2.2 i h' le_rfl (Or.inl (he' ▸ hf))))
    rw [h1,h2,he'];exact Or.inl rfl
  exact ih i hi' (h.1.1.level hi hten hf) (h.2.1.1.level hj (he' ▸ hten) (he' ▸ hf)) he' hai hbi

lemma equal_same (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t) (n : ℕ)
    {x y : ℕ → V} {a b : ℕ}
    (hx : Level M t n x) (hy : Level M t n y) (he : x n = y n)
    (ha : Last M t n x a) (hb : Last M t n y b) :
    Same M t (x a) (y b) := by
  induction n using Nat.strong_induction_on generalizing x y a b with
  | h n ih =>
    have hf : lv M (x n) (n+1) ≠ ⊤ := by
      intro hn
      have h := hx.2.2.1
      rw [ten_lv M _ n,hn,add_top] at h
      exact ENat.natCast_ne_top t h.symm
    obtain ⟨m,z,hz,he',hp,hl⟩ := lv_attain M hf
    have hzl : Level M t m z :=
      ⟨hz,by rw [he',lv_congr M _ hp,hl],by rw [he',hx.2.2.1],by rw [he'];exact hx.2.2.2⟩
    obtain ⟨c,hc⟩ := last_ex t hz
    exact (opposite hM ht hh hx hzl he'.symm (by omega) ha hc
      (fun i hi => ih i hi)).trans
        (opposite hM ht hh hy hzl (he.symm.trans he'.symm) (by omega) hb hc
          (fun i hi => ih i hi)).symm

lemma same_level (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    {a b : ℕ} (hx : Level M t n x) (hy : Level M t m y) (he : x n = y m)
    (ha : Last M t n x a) (hb : Last M t m y b) : Same M t (x a) (y b) := by
  by_cases hp : n%2=m%2
  · have h := hx.2.1
    rw [lv_congr M _ hp,he,hy.2.1] at h
    obtain rfl : m=n := ENat.natCast_inj.mp h
    exact equal_same hM ht hh _ hx hy he ha hb
  exact opposite hM ht hh hx hy he hp ha hb (fun i _ => equal_same hM ht hh i)

def Tag (M : G.Subgraph) (t : ℕ) (v b : V) :=
  (Hi M t v ∧ v=b) ∨
    ∃ n x a, Level M t n x ∧ x n = v ∧ Last M t n x a ∧ x a = b
def Rep (M : G.Subgraph) (t : ℕ) (v b : V) :=
  ∃ w, Hi M (t-1) w ∧ C M (t-1) v w ∧ Tag M t w b

lemma Tag.high {v b : V} (h : Tag M t v b) (hg : Hi M t v) : v = b := by
  rcases h with h|⟨n,x,a,hx,rfl,_⟩
  · exact h.2
  · exact (hg.elim hx.2.2.2 (not_lt.mpr hx.2.2.1.le)).elim

lemma Rep.same (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    {v a b : V} (ha : Rep M t v a) (hb : Rep M t v b) : Same M t a b := by
  obtain ⟨u,hu,hcu,h1⟩ := ha
  obtain ⟨w,hw,hcw,h2⟩ := hb
  have hl : t-1<t := by obtain ⟨k,hk⟩ := ht;omega
  rcases hh _ hl _ _ hu hw (hcu.symm.trans hcw) with rfl | ⟨hm,hf,hg⟩
  · by_cases h : Hi M t u
    · exact Or.inl ((h1.high h).symm.trans (h2.high h))
    rcases h1 with h1|⟨n,x,i,hx,hxe,hi,rfl⟩
    · exact absurd h1.1 h
    rcases h2 with h2|⟨m,y,j,hy,hye,hj,rfl⟩
    · exact absurd h2.1 h
    exact same_level hM ht hh hx hy (hxe.trans hye.symm) hi hj
  · rw [←h1.high (Or.inl hf),←h2.high (Or.inl hg)]
    exact Or.inr ⟨hm.trans (by simp),hf,hg⟩

lemma Full.rep {a : ℕ} (h : Full M t n x) (_he : n%2=0) (ha : Last M t n x a) :
    Rep M t (x n) (x a) := by
  have ht : t-1<t := by obtain ⟨k,hk⟩ := h.1.odd;omega
  obtain ⟨w,haw,hwn,hg,hc,_⟩ := h.proj ha.1 le_rfl (ha.2.1.mono (by omega))
  refine ⟨x w,hg,hc,?_⟩
  by_cases h' : Hi M t (x w)
  · exact Or.inl ⟨h',by rw [show w = a from le_antisymm
      (le_of_not_gt fun hlt => ha.2.2 _ hlt hwn h') haw]⟩
  have hf : ¬ IsNeutral M (x w) := fun h => h' (Or.inl h)
  have hu := hg.resolve_left hf
  have hv := not_lt.mp (fun h => h' (Or.inr h))
  have hten : tenacity M (x w) = t := by
    cases he' : tenacity M (x w) <;> rw [he'] at hu hv
    · simp at hv
    · norm_cast at *;omega
  exact Or.inr ⟨w,x,a,h.1.level hwn hten hf,rfl,ha.prefix haw hwn,rfl⟩

lemma rep_exists (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t) (v : V) :
    ∃ b, Rep M t v b := by
  by_cases hg : Hi M t v
  · exact ⟨v,v,hg.mono (by omega),C.refl _ _,Or.inl ⟨hg,rfl⟩⟩
  have hu := not_lt.mp (fun h => hg (Or.inr h))
  have hd := D_exact M hu
  obtain ⟨n,x,hx,hv,he,hl⟩ := lv_attain M (v:=v) (k:=0)
    (by rw [lv_even M _ rfl,←hd]; exact ENat.natCast_ne_top _)
  rw [lv_even M _ rfl] at hl
  have hd' : D M t (x n) = n := by rw [hv];exact ENat.natCast_inj.mp (hd.trans hl)
  obtain ⟨a,ha⟩ := last_ex t hx
  rw [←hv]; exact ⟨_,(Full.mk_even (short_even M hM ht hh hx he hd') he hd').rep he ha⟩

lemma dpath {v : V} (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    (hd : (D M t v : ℕ∞) = evenLevel M v) :
    ∃ n x a, Full M t n x ∧ x n = v ∧ n%2=0 ∧ evenLevel M v = n ∧ Last M t n x a := by
  obtain ⟨n,x,hx,hv,he,hl⟩ := lv_attain M (v:=v) (k:=0)
    (by rw [lv_even M _ rfl,←hd]; exact ENat.natCast_ne_top _)
  rw [lv_even M _ rfl] at hl
  have hd' : D M t (x n) = n := by rw [hv];exact ENat.natCast_inj.mp (hd.trans hl)
  obtain ⟨a,ha⟩ := last_ex t hx
  exact ⟨n,x,a,Full.mk_even (short_even M hM ht hh hx he hd') he hd',hv,he,hl,ha⟩

lemma pair_edge (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    {v w : V} (hadj : G.Adj v w) (hc : edgeTenacity M v w = t) :
    ∃ a b, Rep M t v a ∧ Rep M t w b ∧ Same M t a b := by
  have hlt : t-1<t := by obtain ⟨k,hk⟩ := ht;omega
  by_cases hm : s(v,w) ∈ M.edgeSet
  · have hv := (teq M hM hm).1.trans hc
    have hw := (teq M hM hm).2.trans hc
    obtain ⟨n,x,a,hx,hv',he,hl,ha⟩ := dpath hM ht hh (D_exact M hv.le)
    subst v
    have hn : 0<n := by
      by_contra! hn
      have h0 : n=0 := by omega
      rw [h0] at hm;exact notfree M hm hx.1.path.2.2.1
    have hm' := (hx.1.path.2.2.2 (n-1) (by omega)).mpr (by omega)
    rw [Nat.sub_add_cancel hn] at hm'
    have heq := Aux_MV1.match_unique M hM (swapped M hm') hm
    have ha' : a<n := lt_of_le_of_ne ha.1 (by
      intro he';have hg := ha.2.1;rw [he'] at hg
      exact (not_lt.mpr hv.le) (hg.resolve_left (notfree M hm)))
    subst w
    refine ⟨x a,x a,hx.rep he ha,?_,Or.inl rfl⟩
    exact ⟨_,Or.inr (by rw [hw];exact_mod_cast hlt),C.refl _ _,Or.inr ⟨n-1,x,a,
      hx.1.level (by omega) hw (notfree M hm'),rfl,ha.prefix (by omega) (by omega),rfl⟩⟩
  obtain ⟨hv,hw⟩ := (D_weak M hadj hm ht).2 hc.le
  obtain ⟨n,x,a,hx,hvx,hn,hl,ha⟩ := dpath hM ht hh hv
  obtain ⟨m,y,b,hy,hwy,hm',hl',hb⟩ := dpath hM ht hh hw
  subst v w
  rw [edgeTenacity,if_neg hm,hl,hl'] at hc
  have h : Pair M t n m x y := ⟨hx,hy,Or.inr ⟨by exact_mod_cast hc,hadj,hm,hn,hm'⟩⟩
  refine ⟨_,_,hx.rep hn ha,hy.rep hm' hb,h.compare ha hb ?_⟩
  intro i hi hj hk he hten hai hbi
  by_cases hf : IsNeutral M (x i)
  · have h1 : a=i := le_antisymm hai.1 (le_of_not_gt (fun h' => hai.2.2 i h' le_rfl (Or.inl hf)))
    have h2 : b=i := le_antisymm hbi.1 (le_of_not_gt (fun h' => hbi.2.2 i h' le_rfl (Or.inl (he ▸ hf))))
    rw [h1,h2,he];exact Or.inl rfl
  exact equal_same hM ht hh i (hx.1.level hi hten hf) (hy.1.level hj (he ▸ hten) (he ▸ hf)) he hai hbi

lemma level_par (k : ℕ) {v : V} (h : lv M v k ≠ ⊤) :
    ∃ i : ℕ, lv M v k = i ∧ i%2=k%2 := by
  obtain ⟨i,_,_,_,hp,hi⟩ := lv_attain M h
  exact ⟨i,hi,hp⟩

lemma edge_odd {v w : V} (h : edgeTenacity M v w = t) : Odd t := by
  let k := if s(v,w) ∈ M.edgeSet then 1 else (0 : ℕ)
  have he : lv M v k + lv M w k + 1 = (t:ℕ∞) := by
    rw [←h]
    unfold edgeTenacity k lv
    split <;> norm_num
  have h1 : lv M v k ≠ ⊤ := by
    intro h';rw [h',top_add,top_add] at he;exact ENat.natCast_ne_top _ he.symm
  have h2 : lv M w k ≠ ⊤ := by
    intro h';rw [h',add_top,top_add] at he;exact ENat.natCast_ne_top _ he.symm
  obtain ⟨i,hi,ip⟩ := level_par _ h1
  obtain ⟨j,hj,jp⟩ := level_par _ h2
  rw [hi,hj] at he
  norm_cast at he
  exact Nat.odd_iff.mpr (by omega)

lemma conn_same (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    {v w : V} (hc : C M t v w) :
    ∀ a b, Rep M t v a → Rep M t w b → Same M t a b := by
  induction hc with
  | refl _ => exact fun _ _ => Rep.same hM ht hh
  | symm _ _ _ ih => exact fun a b ha hb => (ih b a hb ha).symm
  | trans x y z _ _ ih jh =>
    obtain ⟨c,hc⟩ := rep_exists hM ht hh y
    exact fun a b ha hb => (ih a c ha hc).trans (jh c b hc hb)
  | rel v w h =>
    intro a b ha hb
    obtain ⟨h1,h2⟩ := h
    rcases h2.eq_or_lt with he|he
    · obtain ⟨c,d,hc,hd,hcd⟩ := pair_edge hM ht hh h1 he
      exact (Rep.same hM ht hh ha hc).trans (hcd.trans (Rep.same hM ht hh hd hb))
    obtain ⟨u,hu,hcu,hg⟩ := hb
    refine Rep.same hM ht hh ha ⟨u,hu,(C.rel h1 ?_).trans hcu,hg⟩
    cases h : edgeTenacity M v w <;> rw [h] at he
    · simp at he
    · norm_cast at *;omega

lemma rigid (hM : M.IsMatching) (t : ℕ) : Rigid M t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro a b ha hb hc
    by_cases ht : Odd t
    · exact conn_same hM ht ih hc a b
        ⟨_,ha.mono (by omega),C.refl _ _,Or.inl ⟨ha,rfl⟩⟩
        ⟨_,hb.mono (by omega),C.refl _ _,Or.inl ⟨hb,rfl⟩⟩
    have he : ∀ x y, C M t x y → x=y ∨ ∃ s<t, C M s x y := by
      intro x y h
      induction h with
      | refl _ => exact Or.inl rfl
      | symm _ _ _ h =>
        rcases h with rfl|⟨s,hs,hc⟩
        · exact Or.inl rfl
        exact Or.inr ⟨s,hs,hc.symm⟩
      | trans _ _ _ _ _ i j =>
        rcases i with rfl|⟨s,hs,hc⟩;exact j
        rcases j with rfl|⟨r,hr,hd⟩;exact Or.inr ⟨s,hs,hc⟩
        exact Or.inr ⟨max s r,by omega,(hc.mono (le_max_left s r)).trans (hd.mono (le_max_right _ _))⟩
      | rel v w h =>
        obtain ⟨h1,h2⟩ := h
        have hw := lt_of_le_of_ne h2 fun h => ht (edge_odd h)
        obtain ⟨s,hs⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hw)
        rw [← hs] at hw
        exact Or.inr ⟨s,by exact_mod_cast hw,C.rel h1 hs.ge⟩
    rcases he _ _ hc with h | ⟨s,hs,hc⟩
    · exact Or.inl h
    exact (ih s hs a b (ha.mono hs.le) (hb.mono hs.le) hc).imp_right
      fun h => ⟨h.1.trans (by exact_mod_cast hs.le),h.2⟩

end
end MVThreshold

open MVBlossoms
theorem solution {V : Type} {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) (t : ℕ) (a b : V)
    (ha : BergeMatching.Core.IsNeutral M a ∨ (t:ℕ∞) < tenacity M a)
    (hb : BergeMatching.Core.IsNeutral M b ∨ (t:ℕ∞) < tenacity M b)
    (hc : Relation.EqvGen (fun u v => G.Adj u v ∧ edgeTenacity M u v ≤ t) a b) :
    a = b ∨ lm M ≤ t ∧ BergeMatching.Core.IsNeutral M a ∧ BergeMatching.Core.IsNeutral M b :=
  MVThreshold.rigid hM t a b ha hb hc
