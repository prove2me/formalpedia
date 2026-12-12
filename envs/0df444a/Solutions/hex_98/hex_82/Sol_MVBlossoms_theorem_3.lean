-- Prove2me | solution 1 for MVBlossoms.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T15:04:38.25348+00:00
-- url     : https://prove2.me/submissions/f487bdc9-060e-4685-875d-1c0cefd11587

import Mathlib
import Definitions.hex_42.hex_d6.Def_MVBlossoms_IsEvenLevelPath
import Definitions.hex_e9.hex_10.Def_MVBlossoms_IsOddLevelPath
import Definitions.hex_96.hex_7e.Def_MVBlossoms_IsMaxLevelPath
import Definitions.hex_ed.hex_00.Def_MVBlossoms_tenacity
import Definitions.hex_60.hex_ec.Def_MVBlossoms_edgeTenacity
import Definitions.hex_3c.hex_23.Def_MVBlossoms_IsEligible
import Definitions.hex_cf.hex_2b.Def_MVBlossoms_IsBridge
import Definitions.hex_ec.hex_a3.Def_MVBlossoms_baseSet
import Definitions.hex_6e.hex_9d.Def_MVBlossoms_IsBase
import Definitions.hex_65.hex_c2.Def_MVBlossoms_IsEvenLevelFromPath
import Definitions.hex_a2.hex_a2.Def_MVBlossoms_IsOddLevelFromPath
import Definitions.hex_90.hex_1e.Def_MVBlossoms_IsBFSHonestWrt
import Definitions.hex_0a.hex_57.Def_MVBlossoms_blossom
import Definitions.hex_6b.hex_98.Def_MVBlossoms_IsBlossomBase
import Definitions.hex_d3.hex_81.Def_MVBlossoms_IsLaminar
import Definitions.hex_a7.hex_f9.Def_MVBlossoms_blossomsUpTo
import Theorems.hex_a9.hex_e8.Thm_MVBlossoms_threshold_component
import Theorems.hex_9e.hex_2d.Thm_MVBlossoms_lemma_1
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

def Level (M : G.Subgraph) (t n : ℕ) (x : ℕ → V) :=
  APath M n x ∧ lv M (x n) n = n ∧ tenacity M (x n) = t ∧ ¬IsNeutral M (x n)

lemma Level.full (h : Level M t n x) (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t) :
    Full M t n x :=
  Full.mk_hi (short_level M hM ht hh h.1 h.2.1 h.2.2.1 h.2.2.2) h.2.2.1.ge

lemma dpath {v : V} (hM : M.IsMatching) (ht : Odd t) (hh : Hist M t)
    (hd : (D M t v : ℕ∞) = evenLevel M v) :
    ∃ n x a, Full M t n x ∧ x n = v ∧ n%2=0 ∧ evenLevel M v = n ∧ Last M t n x a := by
  obtain ⟨n,x,hx,hv,he,hl⟩ := lv_attain M (v:=v) (k:=0)
    (by rw [lv_even M _ rfl,←hd]; exact ENat.natCast_ne_top _)
  rw [lv_even M _ rfl] at hl
  have hd' : D M t (x n) = n := by rw [hv];exact ENat.natCast_inj.mp (hd.trans hl)
  obtain ⟨a,ha⟩ := last_ex t hx
  exact ⟨n,x,a,Full.mk_even (short_even M hM ht hh hx he hd') he hd',hv,he,hl,ha⟩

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


end
end MVThreshold
/- Walk conversions adapted from shivm's submissions
   55b13c4b-066a-41ee-b957-7812d2d075a7 and 3cfbfc7e-d248-4d23-9c89-82926b97c9b4
   (Apache-2.0). -/
namespace Aux_MVB
open MVBlossoms SimpleGraph
variable {V : Type} {G : SimpleGraph V}
theorem pos_getVert [DecidableEq V] {f v : V} (p : G.Walk f v) (hp : p.IsPath) {k : ℕ} (hk : k ≤ p.length) :
    (p.takeUntil (p.getVert k) (p.getVert_mem_support k)).length = k := by
  have h1 := p.getVert_length_takeUntil (p.getVert_mem_support k)
  exact hp.getVert_injOn (p.length_takeUntil_le_length _) hk h1

theorem lev_of_walk (M : G.Subgraph) {f v : V} (p : G.Walk f v)
    (hp : IsEvenLevelPath M p ∨ IsOddLevelPath M p) :
    APath M p.length p.getVert ∧ lv M (p.getVert p.length) p.length = p.length := by
  have hA : IsAltPathFromUnmatched M p := by rcases hp with h | h <;> exact h.1
  refine ⟨apath_of_walk M p hA, ?_⟩
  rw [p.getVert_length]
  unfold lv
  rcases hp with h | h
  · rw [if_pos (Nat.even_iff.mp h.2.1)]; exact h.2.2.symm
  · rw [if_neg (by have := Nat.odd_iff.mp h.2.1; omega)]; exact h.2.2.symm

end Aux_MVB

namespace Aux_MVB

open MVBlossoms SimpleGraph

variable {V : Type} {G : SimpleGraph V}
theorem bpath_of_walk (M : G.Subgraph) {b v : V} (q : G.Walk b v)
    (hq : IsAltPathFromBase M q) : MVThreshold.Chain M q.length q.getVert := by
  refine ⟨fun i hi => q.adj_getVert_succ hi, fun i j hi hj h => hq.1.getVert_injOn hi hj h,
    fun i hi => ?_⟩
  have hk' : i < q.edges.length := by rw [Walk.length_edges]; exact hi
  rw [← edges_getElem' q i hk', alt_parity q.edges hq.2.1.2 ?_ i hk', Nat.odd_iff]
  intro h0
  obtain ⟨e, he, hne⟩ := hq.2.2
  have h1 : q.edges[0]? = some e := by rw [← List.head?_eq_getElem?]; exact he
  rw [List.getElem?_eq_getElem h0, Option.some.injEq] at h1
  rw [h1]; exact hne

theorem altbase_of_getVert (M : G.Subgraph) {a c : V} (q : G.Walk a c) {n : ℕ} {x : ℕ → V}
    (hn : q.length = n) (hx : ∀ i ≤ n, q.getVert i = x i) (hA : MVThreshold.Chain M n x) (hpos : 0 < n) :
    IsAltPathFromBase M q := by
  have hpath : q.IsPath := by
    rw [← Walk.IsPath.getVert_injOn_iff]
    intro i hi j hj h
    simp only [Set.mem_ofPred_eq] at hi hj
    rw [hx i (by omega), hx j (by omega)] at h
    exact hA.2.1 i j (by omega) (by omega) h
  have hlen : q.edges.length = n := by rw [Walk.length_edges, hn]
  have h0 : 0 < q.edges.length := by omega
  refine ⟨hpath, ⟨hpath.isTrail, ?_⟩, q.edges[0]'h0, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro t ht
    rw [edges_getElem' q t (by omega), edges_getElem' q (t + 1) ht]
    rw [hx t (by omega), hx (t + 1) (by omega), hx (t + 1 + 1) (by omega)]
    rw [hA.2.2 t (by omega), hA.2.2 (t + 1) (by omega)]
    omega
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  · rw [edges_getElem' q 0 h0, hx 0 (by omega), hx (0 + 1) (by omega),
      hA.2.2 0 (by omega)]
    omega

theorem pos_of_altbase (M : G.Subgraph) {b v : V} (q : G.Walk b v)
    (hq : IsAltPathFromBase M q) : 0 < q.length := by
  obtain ⟨e, he, -⟩ := hq.2.2
  have h1 : e ∈ q.edges := List.mem_of_mem_head? (Option.mem_def.mpr he)
  have h2 := List.length_pos_of_mem h1
  rwa [Walk.length_edges] at h2

theorem getVert_dropUntil' [DecidableEq V] {f v u : V} (p : G.Walk f v) (h : u ∈ p.support)
    (i : ℕ) : (p.dropUntil u h).getVert i = p.getVert ((p.takeUntil u h).length + i) := by
  obtain ⟨k, hk⟩ : ∃ k, (p.takeUntil u h).length = k := ⟨_, rfl⟩
  rw [hk]
  conv_rhs => rw [← p.take_spec h]
  rw [Walk.getVert_append, hk, if_neg (by omega), Nat.add_sub_cancel_left]

theorem length_dropUntil' [DecidableEq V] {f v u : V} (p : G.Walk f v) (h : u ∈ p.support) :
    (p.dropUntil u h).length = p.length - (p.takeUntil u h).length := by
  have e := congrArg Walk.length (p.take_spec h)
  rw [Walk.length_append] at e
  omega

end Aux_MVB

namespace MVThreshold
open Aux_MVB MVBlossoms SimpleGraph BergeMatching.Core
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
    {t n m : ℕ} {x y : ℕ → V} {v w b : V}

lemma rigid (hM : M.IsMatching) (t : ℕ) : Rigid M t := threshold_component M hM t
lemma hist (hM : M.IsMatching) (t : ℕ) : Hist M t := fun r _ => rigid hM r
lemma uniq (hM : M.IsMatching) (ht : (t:ℕ∞) < lm M) (ha : Hi M t v) (hb : Hi M t w)
    (h : C M t v w) : v = w :=
  (rigid hM t _ _ ha hb h).resolve_right fun h' => (not_le.mpr ht) h'.1
theorem high_neutral (M : G.Subgraph) (hstd : (t:ℕ∞) < lm M) {f : V}
    (hf : BergeMatching.Core.IsNeutral M f) : (t:ℕ∞) < tenacity M f := by
  have hodd : lm M ≤ oddLevel M f := by
    rcases eq_or_ne (oddLevel M f) ⊤ with h | h
    · rw [h]; exact le_top
    · have h1 : lv M f 1 ≠ ⊤ := by rw [lv_odd M f rfl]; exact h
      obtain ⟨m, y, hy, hyf, hpar, hlen⟩ := lv_attain M h1
      rw [lv_odd M f rfl] at hlen
      rw [hlen]
      refine lm_le M hy (by omega) ?_
      rw [hyf]; exact hf
  calc (t:ℕ∞) < lm M := hstd
    _ ≤ oddLevel M f := hodd
    _ ≤ tenacity M f := by unfold tenacity; exact le_add_self

lemma hi_iff (ht : (t:ℕ∞) < lm M) : Hi M t v ↔ (t:ℕ∞) < tenacity M v :=
  ⟨fun h => h.elim (high_neutral M ht) id,Or.inr⟩

lemma nofree (ht : (t:ℕ∞) < lm M) (hv : tenacity M v ≤ t) : ¬IsNeutral M v :=
  fun hf => not_lt.mpr hv (high_neutral M ht hf)

lemma Last.even {a : ℕ} (ha : Last M t n x a) (hx : Short M t n x)
    (hn : ¬Hi M t (x n)) : a%2=0 := by
  have han := lt_of_le_of_ne ha.1 (fun h => hn (h ▸ ha.2.1))
  by_contra he
  have h := (hx.path.2.2.2 a han).mpr (by omega)
  obtain ⟨h1,h2⟩ := teq M hx.matching h
  exact ha.2.2 _ (by omega) han (Or.inr (by rw [h2,←h1];exact ha.2.1.resolve_left (notfree M h)))

lemma Last.tail {a : ℕ} (ha : Last M t n x a) (hx : Short M t n x)
    (hn : ¬Hi M t (x n)) :
    evenLevel M (x a) = a ∧ (D M t (x a) : ℕ∞) = evenLevel M (x a) ∧
    ∀ i, a ≤ i → i ≤ n → C M t (x a) (x i) := by
  have hpar := ha.even hx hn
  have he := hx.high ha.1 (ha.2.1.mono (by omega))
  rw [lv_even M _ hpar] at he
  have hp := hx.tight a ha.1
  rw [pot,if_pos hpar,(ab0 M (x:=x) (i:=a) (t:=t) fun r hr => ha.2.1.mono hr.le).1] at hp
  have hd : (D M t (x a) : ℕ∞) = evenLevel M (x a) := by
    rw [he];exact_mod_cast (show D M t (x a) = a by omega)
  refine ⟨he,hd,?_⟩
  intro i hai hi
  apply C.connected hai hi hx.path
  intro k hk hk'
  have hn1 : k<n := by omega
  have hl : tenacity M (x (k+1)) ≤ t :=
    not_lt.mp (fun h => ha.2.2 _ (by omega) hn1 (Or.inr h))
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have hd' : (D M t (x k) : ℕ∞) = evenLevel M (x k) := by
      rcases hk.eq_or_lt with rfl|hh
      · exact hd
      exact D_exact M (not_lt.mp (fun h => ha.2.2 _ hh hn1.le (Or.inr h)))
    have hw := (hx.weak hn1 h).1.trans_le (cut_le _ _)
    rw [edgeTenacity,if_neg (fun hh => by have := (hx.path.2.2.2 _ hn1).mp hh;omega),←hd',←D_exact M hl]
    exact_mod_cast hw
  · rw [← (teq M hx.matching ((hx.path.2.2.2 _ hn1).mpr h)).2];exact hl

lemma Level.ofWalk {f v : V} (p : G.Walk f v) (h : IsEvenLevelPath M p ∨ IsOddLevelPath M p)
    (ht : (t:ℕ∞)<lm M) (hv : tenacity M v = t) : Level M t p.length p.getVert :=
  ⟨(lev_of_walk M p h).1,(lev_of_walk M p h).2,by rw [p.getVert_length,hv],
    by rw [p.getVert_length];exact nofree ht hv.le⟩

variable [DecidableEq V]
lemma base_mem_iff (hM : M.IsMatching) (ht : IsEligible M t) (hv : tenacity M v = t) :
    b ∈ baseSet M v ↔ Hi M t b ∧ C M t b v := by
  constructor
  · rintro ⟨f,p,hh,hb,hlt,hall⟩
    let a := (p.takeUntil b hb).length
    have hx := (Level.ofWalk p hh ht.2.2 hv).full hM ht.1 (hist hM t)
    have hn : ¬Hi M t (p.getVert p.length) := by rw [p.getVert_length,hi_iff ht.2.2,hv];simp
    have ha : a ≤ p.length := p.length_takeUntil_le_length _
    have he : p.getVert a = b := p.getVert_length_takeUntil hb
    have hba : Hi M t b := Or.inr (hv ▸ hlt)
    have hu : Last M t p.length p.getVert a := by
      refine ⟨ha,by rw [he];exact hba,?_⟩
      intro i hi hi'
      rw [hi_iff ht.2.2,not_lt,←hv]
      apply hall (p.getVert i) (p.getVert_mem_support i)
      rw [pos_getVert p (hh.elim (fun h => h.1.2.1) (fun h => h.1.2.1)) hi'];exact hi
    have hc := (hu.tail hx.1 hn).2.2 p.length ha le_rfl
    rw [he,p.getVert_length] at hc
    exact ⟨hba,hc⟩
  · rintro ⟨hb,hc⟩
    obtain ⟨f,p,hp,he,hp'⟩ := attain_even M (show evenLevel M v ≠ ⊤ by
      intro h; rw [tenacity,h,top_add] at hv; exact ENat.natCast_ne_top _ hv.symm)
    have hh : IsEvenLevelPath M p ∨ IsOddLevelPath M p := Or.inl ⟨hp,he,hp'⟩
    have hx := (Level.ofWalk p hh ht.2.2 hv).full hM ht.1 (hist hM t)
    have hn : ¬Hi M t (p.getVert p.length) := by rw [p.getVert_length,hi_iff ht.2.2,hv];simp
    obtain ⟨a,ha⟩ := last_ex t hx.1.path
    have hj := (ha.tail hx.1 hn).2.2 p.length ha.1 le_rfl
    rw [p.getVert_length] at hj
    have hba := uniq hM ht.2.2 hb ha.2.1 (hc.trans hj.symm)
    subst b
    refine ⟨f,p,hh,p.getVert_mem_support a,by rw [hv];exact (hi_iff ht.2.2).mp hb,?_⟩
    intro w hw hw'
    rw [pos_getVert p hp.2.1 ha.1] at hw'
    have hi := ha.2.2 _ hw' (p.length_takeUntil_le_length hw)
    rwa [p.getVert_length_takeUntil hw,hi_iff ht.2.2,not_lt,←hv] at hi

lemma based (hM : M.IsMatching) (ht : IsEligible M t) (hv : tenacity M v = t) :
    IsBase M v b ↔ Hi M t b ∧ C M t b v := by
  constructor
  · intro hb;apply (base_mem_iff hM ht hv).mp; rw [show baseSet M v = {b} from hb];exact Set.mem_singleton _
  · rintro ⟨hb,hc⟩
    ext u
    rw [base_mem_iff hM ht hv,Set.mem_singleton_iff]
    exact ⟨fun h => uniq hM ht.2.2 h.1 hb (h.2.trans hc.symm),by rintro rfl;exact ⟨hb,hc⟩⟩

lemma levelBase (hM : M.IsMatching) (ht : IsEligible M t) (hv : tenacity M v = t) :
    ∃ b, IsBase M v b := by
  obtain ⟨n,x,i,hx,he,_,_,hi⟩ := dpath hM ht.1 (hist hM t) (D_exact M hv.le)
  subst v
  have hn : ¬ Hi M t (x n) := by rw [hi_iff ht.2.2,hv];simp
  exact ⟨_,(based hM ht hv).mpr ⟨hi.2.1,(hi.tail hx.1 hn).2.2 _ hi.1 le_rfl⟩⟩

lemma base_pos (hM : M.IsMatching) (ht : IsEligible M t) (hv : tenacity M v = t)
    (hb : IsBase M v b) (hx : Level M t n x) (he : x n = v) :
    ∃ a<n, x a=b ∧ a%2=0 ∧ evenLevel M b = a ∧ Last M t n x a ∧
      ∀ i, a ≤ i → i ≤ n → C M t b (x i) := by
  obtain ⟨hb',hc⟩ := (based hM ht hv).mp hb
  subst v
  have hn : ¬ Hi M t (x n) := by rw [hi_iff ht.2.2,hv];simp
  have hy := hx.full hM ht.1 (hist hM t)
  obtain ⟨a,ha⟩ := last_ex t hx.1
  obtain ⟨he',_,h⟩ := ha.tail hy.1 hn
  have hh := uniq hM ht.2.2 hb' ha.2.1 (hc.trans (h n ha.1 le_rfl).symm)
  subst b
  exact ⟨a,lt_of_le_of_ne ha.1 (fun h => hn (h ▸ ha.2.1)),rfl,ha.even hy.1 hn,he',ha,h⟩

omit [DecidableEq V] in
lemma ten_odd (h : tenacity M v = t) : Odd t := by
  have h1 : lv M v 0 ≠ ⊤ := by
    intro h';rw [ten_lv M _ 0,h',top_add] at h;exact ENat.natCast_ne_top _ h.symm
  have h2 : lv M v 1 ≠ ⊤ := by
    intro h';rw [ten_lv M _ 0,h',add_top] at h;exact ENat.natCast_ne_top _ h.symm
  obtain ⟨i,hi,ip⟩ := level_par _ h1
  obtain ⟨j,hj,jp⟩ := level_par _ h2
  rw [ten_lv M _ 0,hi,hj] at h
  norm_cast at h
  exact Nat.odd_iff.mpr (by omega)
omit [DecidableEq V] in

lemma below {s : ℕ} (h : tenacity M v < ((s+2:ℕ):ℕ∞)) (ho : Odd s) :
    tenacity M v ≤ s := by
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  obtain ⟨k,hk⟩ := ten_odd hr.symm
  rw [←hr] at h ⊢
  norm_cast at h ⊢
  obtain ⟨l,hl⟩ := ho
  omega

omit [DecidableEq V] in
lemma anchor (hM : M.IsMatching) (ht : Odd t) (hv : tenacity M v ≤ t)
    {s : ℕ} (hs : s<t) : ∃ w, Hi M s w ∧ C M s v w := by
  obtain ⟨n,x,_,hx,he,_⟩ := dpath hM ht (hist hM t) (D_exact M hv)
  obtain ⟨j,_,hg,hc⟩ := hx.2 s hs
  rw [he] at hc;exact ⟨_,hg,hc.symm⟩

lemma blossom_iff (hM : M.IsMatching) (ho : Odd t) (ht : (t:ℕ∞)<lm M)
    (hb : Hi M t b) : v ∈ blossom M b t ↔ C M t b v ∧ v ≠ b := by
  induction t using Nat.strong_induction_on generalizing b with
  | h t ih =>
    by_cases hlo : (t:ℕ∞) < tm M
    · have he : blossom M b t = ∅ := by
        match t with
        | 0 => rw [blossom,if_pos hlo]
        | 1 => rw [blossom,if_pos hlo]
        | s+2 => rw [blossom,if_pos hlo]
      simp only [he,Set.mem_empty_iff_false,false_iff]
      exact fun h => h.2 (uniq hM ht (Or.inr (hlo.trans_le (iInf_le _ v))) hb h.1.symm)
    have hel : IsEligible M t := ⟨ho,not_lt.mp hlo,ht⟩
    have hT (w : V) : w ∈ Tset M b t ↔ tenacity M w = t ∧ C M t b w := by
      change tenacity M w = t ∧ IsBase M w b ↔ _
      exact ⟨fun h => ⟨h.1,((based hM hel h.1).mp h.2).2⟩,
        fun h => ⟨h.1,(based hM hel h.1).mpr ⟨hb,h.2⟩⟩⟩
    have hne (w : V) (hw : tenacity M w = t) : w ≠ b := by
      rintro rfl;exact not_lt.mpr hw.le ((hi_iff ht).mp hb)
    have hv : C M t b v → v ≠ b → tenacity M v ≤ t := fun hc hn =>
      not_lt.mp (fun h => hn (uniq hM ht (Or.inr h) hb hc.symm))
    cases t with
    | zero => exact False.elim (by simp at ho)
    | succ t =>
      cases t with
      | zero =>
        rw [blossom,if_neg hlo,hT]
        refine ⟨fun h => ⟨h.2,hne v h.1⟩,fun h => ⟨?_,h.1⟩⟩
        have h1 := hv h.1 h.2
        obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
        obtain ⟨l,hl⟩ := ten_odd hr.symm
        rw [←hr] at h1 ⊢
        norm_cast at *;omega
      | succ s =>
        have hs : s<s+2 := by omega
        have ht' : (s:ℕ∞) < lm M := lt_trans (ENat.natCast_lt_natCast.mpr hs) ht
        have ho' : Odd s := by obtain ⟨k,hk⟩ := ho; exact Nat.odd_iff.mpr (by omega)
        rw [blossom,if_neg hlo,Set.mem_union,hT]
        simp only [Set.mem_iUnion,Set.mem_union,Set.mem_singleton_iff,hT]
        constructor
        · rintro (h|⟨w,hw,hv'⟩)
          · exact ⟨h.2,hne v h.1⟩
          have hg : Hi M s w ∧ C M (s+2) b w := by
            rcases hw with ⟨h1,h2⟩|rfl
            · exact ⟨Or.inr (by rw [h1];exact_mod_cast hs),h2⟩
            · exact ⟨hb.mono hs.le,C.refl _ _⟩
          obtain ⟨hc,hneq⟩ := (ih s hs ho' ht' hg.1).mp hv'
          refine ⟨hg.2.trans (hc.mono hs.le),fun h => hneq ?_⟩
          exact uniq hM ht' (by rw [h];exact hb.mono hs.le) hg.1 hc.symm
        · rintro ⟨hc,hn⟩
          rcases (hv hc hn).eq_or_lt with h|h
          · exact Or.inl ⟨h,hc⟩
          have h1 := below h ho'
          obtain ⟨w,hw,hc'⟩ := anchor hM ho (hv hc hn) hs
          have he : C M (s+2) b w := hc.trans (hc'.mono hs.le)
          refine Or.inr ⟨w,?_,(ih s hs ho' ht' hw).mpr ⟨hc'.symm,fun h => ?_⟩⟩
          · by_cases h : w=b
            · exact Or.inr h
            have hle : tenacity M w ≤ ((s+2:ℕ):ℕ∞) :=
              not_lt.mp fun h' => h (uniq hM ht (Or.inr h') hb he.symm)
            exact Or.inl ⟨hle.eq_or_lt.elim id (fun hlt =>
              ((not_le.mpr ((hi_iff ht').mp hw)) (below hlt ho')).elim),he⟩
          · rw [h] at h1; exact not_le.mpr ((hi_iff ht').mp hw) h1

lemma bl_disjoint (hM : M.IsMatching) (ht : IsEligible M t) {b' : V}
    (hb : IsBlossomBase M b t) (hb' : IsBlossomBase M b' t) (hn : b ≠ b') :
    Disjoint (blossom M b t) (blossom M b' t) := by
  apply Set.disjoint_left.mpr
  intro v hv hv'
  have h := (blossom_iff hM ht.1 ht.2.2 (Or.inr hb.2)).mp hv
  have h' := (blossom_iff hM ht.1 ht.2.2 (Or.inr hb'.2)).mp hv'
  exact hn (uniq hM ht.2.2 (Or.inr hb.2) (Or.inr hb'.2) (h.1.trans h'.1.symm))

lemma bl_sub (hM : M.IsMatching) {s : ℕ} {b' : V}
    (hs : IsEligible M s) (ht : IsEligible M t)
    (hb : IsBlossomBase M b s) (hb' : IsBlossomBase M b' t) (hst : s ≤ t)
    (hn : ¬ Disjoint (blossom M b s) (blossom M b' t)) :
    blossom M b s ⊆ blossom M b' t := by
  obtain ⟨w,hw,hw'⟩ := Set.not_disjoint_iff.mp hn
  have h := (blossom_iff hM hs.1 hs.2.2 (Or.inr hb.2)).mp hw
  have h' := (blossom_iff hM ht.1 ht.2.2 (Or.inr hb'.2)).mp hw'
  intro v hv
  have hc := (blossom_iff hM hs.1 hs.2.2 (Or.inr hb.2)).mp hv
  refine (blossom_iff hM ht.1 ht.2.2 (Or.inr hb'.2)).mpr
    ⟨h'.1.trans ((h.1.symm.trans hc.1).mono hst),fun he => hc.2 ?_⟩
  exact uniq hM hs.2.2 (by rw [he];exact (show Hi M t b' from Or.inr hb'.2).mono hst)
    (Or.inr hb.2) hc.1.symm

lemma laminar (hM : M.IsMatching) (t : ℕ) : IsLaminar (blossomsUpTo M t) := by
  rintro X ⟨r,a,hr,_,ha,rfl⟩ Y ⟨s,b,hs,_,hb,rfl⟩
  by_cases h : Disjoint (blossom M a r) (blossom M b s)
  · exact Or.inl h
  exact Or.inr ((le_total r s).imp (fun hle => bl_sub hM hr hs ha hb hle h)
    (fun hle => bl_sub hM hs hr hb ha hle (fun e => h e.symm)))


section Distances
omit [DecidableEq V]
lemma cut_eq {u : ℕ∞} (hu : u ≤ t) : cut t u = u.toNat := by
  unfold cut;rw [min_eq_right hu]

lemma weak_tight {s : ℕ} (ht : Odd t) (h : Short M s n x) (hst : t ≤ s)
    {i : ℕ} (hi : i < n) (he : i%2=0) (hw : edgeTenacity M (x i) (x (i+1)) ≤ t) :
    pot M t x (i+1) = pot M t x i + 1 := by
  have hp : s(x i,x (i+1)) ∉ M.edgeSet := fun h' => by have := (h.path.2.2.2 _ hi).mp h';omega
  obtain ⟨ha,hb⟩ := (D_weak M (h.path.1 _ hi) hp ht).2 hw
  have hd : D M t (x i) + D M t (x (i+1)) + 1 = cut t (edgeTenacity M (x i) (x (i+1))) := by
    apply ENat.natCast_inj.mp
    rw [cut_finite hw,edgeTenacity,if_neg hp,Nat.cast_add,Nat.cast_add,Nat.cast_one,ha,hb]
  have h1 := deficit t (edgeTenacity M (x i) (x (i+1)))
  have h2 : A M t x i + B M t x (i+1) = (∑ r ∈ Finset.range t,
      if edgeTenacity M (x i) (x (i+1)) ≤ r then 1 else 0) := by
    rw [A,B,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr => (h.weak hi he).2 _ ((Finset.mem_range.mp hr).trans_le hst)
  simp only [pot,if_pos he,if_neg (show ¬(i+1)%2=0 by omega)]
  omega

lemma matched_tight (ht : Odd t) {s : ℕ} (h : Short M s n x) {i : ℕ} (hi : i < n) (hm : i%2=1) :
    pot M t x (i+1) = pot M t x i + 1 := by
  have hd := D_match M h.matching ((h.path.2.2.2 i hi).mpr hm) ht
  have h1 := deficit t (tenacity M (x i))
  have h2 : A M t x (i+1) + B M t x i = (∑ r ∈ Finset.range t, if tenacity M (x i) ≤ r then 1 else 0) := by
    rw [A,B,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => mat_step M h.matching (Chain.of_APath M h.path) hi hm r
  simp only [pot,if_pos (show (i+1)%2=0 by omega),if_neg (show ¬ i%2=0 by omega)]
  omega

lemma block_dist {s : ℕ} (ht : Odd t) (h : Short M s n x) (hst : t ≤ s)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    (hc : ∀ k, i ≤ k → k < j → edgeTenacity M (x k) (x (k+1)) ≤ t) :
    pot M t x j - pot M t x i = (j - i : ℤ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj' ih =>
    have hi := ih (by omega) (fun k h1 h2 => hc _ h1 (by omega))
    have he : pot M t x (j+1) = pot M t x j + 1 :=
      (Nat.mod_two_eq_zero_or_one j).elim (fun e => weak_tight ht h hst hj e (hc _ hj' (by omega)))
        (matched_tight ht h hj)
    omega

lemma pot_hi {i : ℕ} (h : (t:ℕ∞) ≤ tenacity M (x i)) :
    pot M t x i = if i%2=0 then (D M t (x i):ℤ) else (t:ℤ)-D M t (x i) := by
  obtain ⟨ha,hb⟩ := ab0 M (x:=x) (i:=i) (t:=t) fun r hr =>
    Or.inr (lt_of_lt_of_le (by exact_mod_cast hr) h)
  simp only [pot,ha,hb,Nat.cast_zero,sub_zero,add_zero]

def goal (M : G.Subgraph) (t : ℕ) (v : V) (k : ℕ) : ℤ :=
  if k%2=0 then D M t v else (t:ℤ)-D M t v

lemma bound_from (hM : M.IsMatching) (ht : Odd t) (ht' : (t:ℕ∞) < lm M)
    (hv : tenacity M v = t) (hb : (t:ℕ∞) < tenacity M b)
    (q : G.Walk b v) (hq : IsAltPathFromBase M q) :
    goal M t v q.length ≤ (D M t b : ℤ) + q.length := by
  have hc := bpath_of_walk M q hq
  have hp := proper M hc (Or.inr (by rw [q.getVert_length]; exact nofree ht' hv.le))
  have hh := slope M hM ht (hist hM t) hc hp (Nat.zero_le q.length) le_rfl
  rw [pot_hi (x:=q.getVert) (i:=q.length) (t:=t) (by rw [q.getVert_length,hv]),
    pot_hi (x:=q.getVert) (i:=0) (t:=t) (by rw [q.getVert_zero];exact hb.le),
    q.getVert_length,q.getVert_zero,if_pos (by decide : 0%2=0)] at hh
  unfold goal
  omega

lemma optimal (hM : M.IsMatching) (ht : Odd t) (ht' : (t:ℕ∞)<lm M)
    (hv : tenacity M v = t) (hb : (t:ℕ∞)<tenacity M b)
    (q : G.Walk b v) (hq : IsAltPathFromBase M q)
    (hd : goal M t v q.length = (D M t b : ℤ) + q.length) :
    (Even q.length → IsEvenLevelFromPath M q) ∧ (Odd q.length → IsOddLevelFromPath M q) := by
  have h (r : G.Walk b v) (hr : IsAltPathFromBase M r) (he : r.length%2=q.length%2) :
      q.length ≤ r.length := by
    have hx := bound_from hM ht ht' hv hb r hr
    unfold goal at hx hd;rw [he] at hx;omega
  constructor
  · intro he
    refine ⟨hq,he,le_antisymm ?_ ?_⟩
    · apply le_iInf; intro r; apply le_iInf; intro hr;apply le_iInf;intro he'
      exact_mod_cast h r hr ((Nat.even_iff.mp he').trans (Nat.even_iff.mp he).symm)
    · exact iInf_le_of_le q (iInf_le_of_le hq (iInf_le_of_le he le_rfl))
  · intro he
    refine ⟨hq,he,le_antisymm ?_ ?_⟩
    · apply le_iInf; intro r; apply le_iInf; intro hr;apply le_iInf;intro he'
      exact_mod_cast h r hr ((Nat.odd_iff.mp he').trans (Nat.odd_iff.mp he).symm)
    · exact iInf_le_of_le q (iInf_le_of_le hq (iInf_le_of_le he le_rfl))
end Distances

omit [DecidableEq V] in
lemma shifted (h : APath M n x) {i j : ℕ} (hi : i%2=0) (hj : j ≤ n) (hij : i ≤ j) :
    Chain M (j-i) (fun k => x (i+k)) := by
  refine ⟨fun k hk => h.1 (i+k) (by omega), fun k l hk hl he =>
    Nat.add_left_cancel (h.2.1 _ _ (by omega) (by omega) he),?_⟩
  intro k hk
  exact (h.2.2.2 (i+k) (by omega)).trans (by omega)

omit [DecidableEq V] in
lemma turned (h : APath M n x) {i j : ℕ} (hj' : j%2=1) (hj : j ≤ n) :
    Chain M (j-i) (fun k => x (j-k)) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    dsimp only;rw [show j-k=j-(k+1)+1 by omega]
    exact (h.1 _ (by omega)).symm
  · intro k l hk hl he
    have := h.2.1 (j-k) (j-l) (by omega) (by omega) he
    omega
  · intro k hk
    dsimp only;rw [show j-k=j-(k+1)+1 by omega,Sym2.eq_swap,h.2.2.2 _ (by omega)]
    omega

lemma decompose (hM : M.IsMatching) (ht : IsEligible M t) (hv : tenacity M v = t)
    (hb : IsBase M v b) {f : V} (p : G.Walk f v) (hp : IsEvenLevelPath M p ∨ IsOddLevelPath M p) :
    ∃ (p₁ : G.Walk f b) (q : G.Walk b v), p = p₁.append q ∧
      IsEvenLevelPath M p₁ ∧ (Even p.length → IsEvenLevelFromPath M q) ∧
      (Odd p.length → IsOddLevelFromPath M q) ∧ ∀ u ∈ q.support, u ∈ blossom M b t ∨ u=b := by
  have hx := Level.ofWalk p hp ht.2.2 hv
  have hy := hx.full hM ht.1 (hist hM t)
  obtain ⟨a,ha,he,hpar,hlev,_,hc⟩ := base_pos hM ht hv hb hx p.getVert_length
  have hm : b ∈ p.support := by rw [←he];exact p.getVert_mem_support a
  have hpa : (p.takeUntil b hm).length=a :=
    hx.1.2.1 _ _ (p.length_takeUntil_le_length hm) ha.le ((p.getVert_length_takeUntil hm).trans he.symm)
  have hl : (p.dropUntil b hm).length = p.length-a := by rw [length_dropUntil',hpa]
  have hg : ∀ i ≤ p.length-a, (p.dropUntil b hm).getVert i = p.getVert (a+i) := by
    intro i _;rw [getVert_dropUntil',hpa]
  have hq := altbase_of_getVert M _ hl hg (shifted hx.1 hpar le_rfl ha.le) (by omega)
  have hh := ((based hM ht hv).mp hb).1
  have hhb := (hi_iff ht.2.2).mp hh
  have hn := hy.1.tight _ le_rfl
  have hta := hy.1.tight _ ha.le
  rw [pot_hi (x:=p.getVert) (i:=p.length) (t:=t) (by rw [p.getVert_length,hv]),p.getVert_length] at hn
  rw [pot_hi (x:=p.getVert) (i:=a) (t:=t) (by rw [he];exact hhb.le),if_pos hpar,he] at hta
  obtain ⟨hov,hoo⟩ := optimal hM ht.1 ht.2.2 hv hhb _ hq (by
    rw [hl,goal];split_ifs at hn ⊢ <;> omega)
  refine ⟨_,_,(p.take_spec hm).symm,?_,?_,?_,?_⟩
  · refine ⟨alt_of_getVert M _ hpa (fun i hi => Walk.getVert_takeUntil hm (by omega))
      (hx.1.prefix ha.le), Nat.even_iff.mpr (by omega), by rw [hpa,hlev]⟩
  · intro h;apply hov;rw [Nat.even_iff];rw [Nat.even_iff] at h;omega
  · intro h;apply hoo;rw [Nat.odd_iff];rw [Nat.odd_iff] at h;omega
  · intro u hu
    obtain ⟨i,hi,hi'⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    by_cases h : u=b
    · exact Or.inr h
    left
    refine (blossom_iff hM ht.1 ht.2.2 hh).mpr ⟨?_,h⟩
    rw [←hi,hg _ (by omega)]
    exact hc _ (by omega) (by omega)


lemma between {f u : V} (p : G.Walk f u) (hp : p.IsPath) {i j : ℕ} (hij : i≤j) (hj : j≤p.length) :
    ∃ (p₁ : G.Walk f (p.getVert i)) (q : G.Walk (p.getVert i) (p.getVert j))
      (p₂ : G.Walk (p.getVert j) u), p = p₁.append (q.append p₂) ∧
      q.length=j-i ∧ ∀ k ≤ j-i, q.getVert k=p.getVert (i+k) := by
  have hm := p.getVert_mem_support i
  have he := pos_getVert p hp (hij.trans hj)
  let r := p.dropUntil _ hm
  have hl : r.length=p.length-i := by unfold r;rw [length_dropUntil',he]
  have hg (k : ℕ) : r.getVert k=p.getVert (i+k) := by unfold r;rw [getVert_dropUntil',he]
  have hn : p.getVert j ∈ r.support :=
    Walk.mem_support_iff_exists_getVert.mpr ⟨j-i,by rw [hg,Nat.add_sub_of_le hij],by omega⟩
  have hq : (r.takeUntil _ hn).length=j-i := by
    have ha := r.length_takeUntil_le_length hn
    have hb := hp.getVert_injOn (show i+(r.takeUntil _ hn).length ≤ p.length by omega) hj
      ((hg _).symm.trans (r.getVert_length_takeUntil hn))
    omega
  refine ⟨p.takeUntil _ hm,_,r.dropUntil _ hn,?_,hq,?_⟩
  · rw [r.take_spec hn];exact (p.take_spec hm).symm
  · intro k hk
    rw [Walk.getVert_takeUntil hn (by omega),hg]

lemma honesty (hM : M.IsMatching) (ht : IsEligible M t)
    {u f : V} (p : G.Walk f u) (hp : IsEvenLevelPath M p)
    (hw : w ∈ p.support) (hv : tenacity M w = t) (hb : IsBase M w b) :
    b ∈ p.support ∧ IsBFSHonestWrt M p w b := by
  obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  subst w
  obtain ⟨hh,hc⟩ := (based hM ht hv).mp hb
  let s := 2*(t+p.length)+1
  have hs : Odd s := ⟨t+p.length,rfl⟩
  have hts : t<s := by unfold s;omega
  have hd : D M s (p.getVert p.length) = p.length := by
    apply ENat.natCast_inj.mp
    rw [p.getVert_length,D_small M, hp.2.2]
    rw [←hp.2.2];norm_cast;unfold s;omega
  have hx := apath_of_walk M p hp.1
  have hy := Full.mk_even (short_even M hM hs (hist hM s) hx (Nat.even_iff.mp hp.2.1) hd)
    (Nat.even_iff.mp hp.2.1) hd
  have hn : ¬Hi M t (p.getVert i) := by rw [hi_iff ht.2.2,hv];simp
  by_cases seen : Seen M p.getVert i t
  · obtain ⟨j,hji,hj,hpar,hij,_,hed⟩ := hy.1.back hts hi hn seen
    have be := uniq hM ht.2.2 hh hj (hc.trans hij)
    subst b
    obtain ⟨p₁,q,p₂,he,hl,hg⟩ := between p hp.1.2.1 hji.le hi
    have hq := altbase_of_getVert M q hl hg (shifted hx hpar hi hji.le) (by omega)
    have hhb := (hi_iff ht.2.2).mp hj
    have hh' := block_dist ht.1 hy.1 hts.le hji.le hi hed
    rw [pot_hi (x:=p.getVert) (i:=i) hv.ge,pot_hi (x:=p.getVert) (i:=j) hhb.le,if_pos hpar] at hh'
    exact ⟨p.getVert_mem_support j,q,Or.inl ⟨p₁,p₂,he⟩,
      optimal hM ht.1 ht.2.2 hv hhb q hq (by rw [hl,goal];split_ifs at hh' ⊢ <;> omega)⟩
  · obtain ⟨j,hij,hj',hj,hpar,hc',_,hed⟩ := hy.forward hts hi seen
    have be := uniq hM ht.2.2 hh hj (hc.trans hc')
    subst b
    obtain ⟨p₁,q,p₂,he,hl,hg⟩ := between p hp.1.2.1 hij.le hj'
    have hl' : q.reverse.length=j-i := by rw [Walk.length_reverse,hl]
    have hg' : ∀ k ≤ j-i, q.reverse.getVert k = p.getVert (j-k) := by
      intro k hk;rw [Walk.getVert_reverse,hl,hg _ (by omega),show i+(j-i-k)=j-k by omega]
    have hq := altbase_of_getVert M _ hl' hg' (turned (i:=i) hx hpar hj') (by omega)
    have hhb := (hi_iff ht.2.2).mp hj
    have hh' := block_dist ht.1 hy.1 hts.le hij.le hj' hed
    rw [pot_hi (x:=p.getVert) (i:=i) hv.ge,pot_hi (x:=p.getVert) (i:=j) hhb.le,
      if_neg (by omega : ¬j%2=0)] at hh'
    exact ⟨p.getVert_mem_support j,q.reverse,Or.inr ⟨p₁,p₂,by rw [Walk.reverse_reverse];exact he⟩,
      optimal hM ht.1 ht.2.2 hv hhb _ hq (by rw [hl',goal];split_ifs at hh' ⊢ <;> omega)⟩


section Bridge
omit [DecidableEq V] in
lemma pred_bounds (hu : s(v,w) ∉ M.edgeSet) (hp : IsPred M v w) :
    edgeTenacity M v w ≤ tenacity M w ∧ oddLevel M w ≤ evenLevel M w := by
  obtain ⟨f,q,h,hq⟩ := hp
  obtain ⟨hx,hl⟩ := lev_of_walk M _ hq.1
  have h1 : (q.concat h).getVert q.length=v := by
    rw [Walk.concat_eq_append,Walk.getVert_append',if_pos le_rfl,q.getVert_length]
  have h2 : (q.concat h).getVert (q.length+1)=w := by
    rw [←Walk.length_concat];exact Walk.getVert_length _
  have h3 : q.length < (q.concat h).length := by rw [Walk.length_concat];omega
  have hpar := hx.2.2.2 q.length h3
  rw [h1,h2] at hpar
  have he : q.length%2=0 := by have := mt hpar.mpr hu;omega
  rw [Walk.getVert_length,Walk.length_concat,lv_odd M _ (by omega)] at hl
  have ha := lv_le M (hx.prefix h3.le) rfl
  rw [h1,lv_even M _ he] at ha
  have hb := hq.2
  rw [Walk.length_concat,minLevel] at hb
  refine ⟨?_,by rw [hl,hb];exact min_le_left _ _⟩
  rw [edgeTenacity,if_neg hu,tenacity,hl,add_comm (evenLevel M v),add_assoc,Nat.cast_add,Nat.cast_one]
  exact add_le_add le_rfl (add_le_add ha le_rfl)

lemma middle (hM : M.IsMatching) (ht : IsEligible M t)
    (hx : Level M t n x) (hn : (n : ℕ∞) = maxLevel M (x n)) :
    ∃ a, Last M t n x a ∧ a%2=0 ∧ 2*a<t ∧ t<2*n := by
  have hv := hx.2.2.1
  obtain ⟨b,hb⟩ := levelBase hM ht hv
  obtain ⟨a,ha,he,hpar,hlev,hl,_⟩ := base_pos hM ht hv hb hx rfl
  have heq := ten_lv M (x n) n
  rw [hv,hx.2.1] at heq
  obtain ⟨m,y,hy,hyv,hm,hm'⟩ := lv_attain M (v:=x n) (k:=n+1)
    (fun h => by rw [h,add_top] at heq;exact ENat.natCast_ne_top _ heq)
  have hy' : Level M t m y :=
    ⟨hy,by rw [hyv,lv_congr M _ hm,hm'],by rw [hyv,hv],by rw [hyv];exact hx.2.2.2⟩
  obtain ⟨a',ha',_,_,hlev',_⟩ := base_pos hM ht hv hb hy' hyv
  have ham : a=a' := ENat.natCast_inj.mp (hlev.symm.trans hlev')
  have hmn : m≤n := by
    apply ENat.natCast_le_natCast.mp
    rw [←hm',hn,maxLevel,lv];split <;> first | exact le_max_left _ _ | exact le_max_right _ _
  rw [hm'] at heq
  norm_cast at heq
  obtain ⟨k,hk⟩ := ht.1
  exact ⟨a,hl,hpar,by omega,by omega⟩

omit [DecidableEq V] in
lemma cross (hx : Short M t n x) (hv : tenacity M (x n)=t)
    {a : ℕ} (ha : Last M t n x a) (ha' : 2*a<t) (hn : t<2*n) :
    ∃ i, a ≤ i ∧ i < n ∧ Seen M x i (t-1) ∧ (Hi M (t-1) (x i) → 2*i<t) ∧
      (Hi M (t-1) (x (i+1)) → t<2*(i+1)) ∧ R M x (i+1) (t-1)=0 := by
  have hh := ha.2.1.mono (show t-1≤t by omega)
  let P := fun i => a ≤ i ∧ Seen M x i (t-1) ∧ (Hi M (t-1) (x i) → 2*i<t)
  obtain ⟨i,hi,⟨hai,hseen,hleft⟩,hmax⟩ :=
    exists_greatest P ha.1 ⟨le_rfl,⟨a,le_rfl,hh,C.refl _ _⟩,fun _ => ha'⟩
  have hi' : i<n := by
    by_contra! h
    have h' : Hi M (t-1) (x i) := Or.inr (by rw [show i=n by omega,hv];exact_mod_cast (show t-1<t by omega))
    have := hleft h'
    omega
  have hright := hmax (i+1) (by omega) hi'
  refine ⟨i,hai,hi',hseen,hleft,?_,?_⟩
  · intro hg
    have h : ¬2*(i+1)<t := fun he =>
      hright ⟨by omega,⟨i+1,le_rfl,hg,C.refl _ _⟩, fun _ => he⟩
    obtain ⟨k,hk⟩ := hx.odd
    omega
  · exact if_neg (fun hh => hright ⟨by omega,hh.2,fun he => absurd he hh.1⟩)


omit [DecidableEq V] in
lemma narrow (ht : edgeTenacity M v w=t) (hu : s(v,w) ∉ M.edgeSet)
    (hp : IsPred M v w) : (t:ℕ∞)≤tenacity M w ∧
    (t:ℕ∞) ≤ evenLevel M w + evenLevel M w ∧ oddLevel M w ≤ evenLevel M w := by
  obtain ⟨he,ho⟩ := pred_bounds hu hp
  rw [ht] at he
  exact ⟨he,he.trans (add_le_add le_rfl ho),ho⟩

omit [DecidableEq V] in
lemma weakBridge (hx : Short M t n x) {a i : ℕ} (ha : Last M t n x a)
    (hai : a ≤ i) (hi : i<n) (he : i%2=0)
    (hs : Seen M x i (t-1)) (hl : Hi M (t-1) (x i) → 2*i<t)
    (hr : Hi M (t-1) (x (i+1)) → t<2*(i+1)) (hz : R M x (i+1) (t-1)=0)
    (hn : ¬Hi M t (x n)) :
    IsBridge M (x i) (x (i+1)) ∧ edgeTenacity M (x i) (x (i+1)) = t := by
  have hu : s(x i,x (i+1)) ∉ M.edgeSet := fun h => by
    have := (hx.path.2.2.2 _ hi).mp h;omega
  have hten : tenacity M (x (i+1)) ≤ t :=
    not_lt.mp (fun h => ha.2.2 _ (by omega) hi (Or.inr h))
  have hd : (D M t (x i) : ℕ∞) = evenLevel M (x i) := by
    rcases hai.eq_or_lt with rfl|hh
    · exact (ha.tail hx hn).2.1
    exact D_exact M (not_lt.mp (fun h => ha.2.2 _ hh hi.le (Or.inr h)))
  have hprev : t-1<t := by obtain ⟨k,hk⟩ := hx.odd;omega
  have hp : (↑(t-1):ℕ∞)<t := by exact_mod_cast hprev
  have heq := (hx.weak hi he).2 (t-1) hprev
  have he' : (↑(t-1):ℕ∞)<edgeTenacity M (x i) (x (i+1)) := by
    apply not_le.mp;intro h
    rw [if_pos h,hz,L,if_pos hs] at heq;omega
  have hE : edgeTenacity M (x i) (x (i+1)) = t := by
    have hw := (hx.weak hi he).1.trans_le (cut_le _ _)
    rw [edgeTenacity,if_neg hu,←hd,←D_exact M hten] at he' ⊢
    norm_cast at he' ⊢
    omega
  refine ⟨⟨hx.path.1 i hi,?_⟩,hE⟩
  rintro (h|h)
  · obtain ⟨hT,_,ho⟩ := narrow hE hu h
    have hg : Hi M (t-1) (x (i+1)) := Or.inr (hp.trans_le hT)
    have hh := hx.high hi hg
    rw [lv_odd M _ (by omega)] at hh
    have h₂ : ((i+1:ℕ):ℕ∞) + (i+1:ℕ) ≤ t := by
      rw [←hh];exact (add_le_add ho le_rfl).trans hten
    norm_cast at h₂
    have := hr hg
    omega
  · have hE' : edgeTenacity M (x (i+1)) (x i) = t := by
      unfold edgeTenacity at hE ⊢
      rw [Sym2.eq_swap,if_neg hu,add_comm (evenLevel M (x (i+1)))]
      rwa [if_neg hu] at hE
    obtain ⟨hT,h₂,_⟩ := narrow hE' (by rwa [Sym2.eq_swap]) h
    have hg : Hi M (t-1) (x i) := Or.inr (hp.trans_le hT)
    have hh := hx.high hi.le hg
    rw [lv_even M _ he] at hh
    rw [hh] at h₂
    norm_cast at h₂
    have := hl hg
    omega

lemma strongBridge [Fintype V] (ht : IsEligible M t) (hx : Short M t n x)
    {a i : ℕ} (ha : Last M t n x a) (ha' : a%2=0)
    (hai : a ≤ i) (hi : i<n) (he : i%2=1)
    (hs : Seen M x i (t-1)) (hl : Hi M (t-1) (x i) → 2*i<t)
    (hr : Hi M (t-1) (x (i+1)) → t<2*(i+1)) (hz : R M x (i+1) (t-1)=0) :
    IsBridge M (x i) (x (i+1)) ∧ edgeTenacity M (x i) (x (i+1)) = t := by
  have hm := (hx.path.2.2.2 i hi).mpr he
  obtain ⟨hae,hbe⟩ := teq M hx.matching hm
  have hh : (↑(t-1):ℕ∞)<edgeTenacity M (x i) (x (i+1)) := by
    apply not_le.mp;intro h
    have hl' : ¬Hi M (t-1) (x (i+1)) :=
      not_or.mpr ⟨notfree M (swapped M hm),not_lt.mpr (hbe.le.trans h)⟩
    obtain ⟨j,hj,hg,hc⟩ := hs
    have hs' : Seen M x (i+1) (t-1) :=
      ⟨j,by omega,hg,hc.trans (C.rel (hx.path.1 i hi) h)⟩
    rw [R,if_pos ⟨hl',hs'⟩] at hz;omega
  have h₁ : Hi M (t-1) (x i) := Or.inr (by rwa [hae])
  have h₂ : Hi M (t-1) (x (i+1)) := Or.inr (by rwa [hbe])
  have hmid : t=2*i+1 := by have := hl h₁;have := hr h₂;omega
  have hten : edgeTenacity M (x i) (x (i+1)) ≤ t := by
    rw [←hae];exact not_lt.mp (fun h => ha.2.2 _ (by omega) hi.le (Or.inr h))
  have hE : edgeTenacity M (x i) (x (i+1)) = t := by
    have hc := cut_finite hten
    rw [←hc] at hh hten ⊢
    norm_cast at hh hten ⊢
    omega
  have hb := (lemma_1 M hx.matching (ht.2.1.trans_lt ht.2.2) _ _ hm
    (by rw [hE];exact ENat.natCast_ne_top _)).2.2 i (by rw [hE,hmid])
  have ho := hx.high hi.le h₁
  rw [lv_odd M _ he] at ho
  refine ⟨hb.mpr ⟨ho,?_⟩,hE⟩
  rw [edgeTenacity,if_pos hm,ho,hmid] at hE
  have hb' := cut_finite (le_trans le_add_self (show (i:ℕ∞) + oddLevel M (x (i+1)) ≤ ((2*i+1:ℕ):ℕ∞)
    from le_trans le_self_add hE.le))
  rw [←hb'] at hE ⊢
  norm_cast at hE ⊢
  omega
end Bridge


lemma bridge [Fintype V] (hM : M.IsMatching) (ht : IsEligible M t) (hv : tenacity M v = t)
    {f : V} (p : G.Walk f v) (hp : IsMaxLevelPath M p) :
    ∃ u w : V, s(u,w) ∈ p.edges ∧ IsBridge M u w ∧ edgeTenacity M u w=t := by
  have hx := Level.ofWalk p hp.1 ht.2.2 hv
  obtain ⟨a,ha,he,h₁,h₂⟩ := middle hM ht hx (by rw [p.getVert_length];exact hp.2)
  have hy := (hx.full hM ht.1 (hist hM t)).1
  obtain ⟨i,hai,hi,hs,hl,hr,hz⟩ := cross hy hx.2.2.1 ha h₁ h₂
  refine ⟨p.getVert i,p.getVert (i+1),?_,?_⟩
  · rw [←edges_getElem' p i (by rw [Walk.length_edges];exact hi)]
    exact List.getElem_mem _
  · rcases Nat.mod_two_eq_zero_or_one i with h|h
    · exact weakBridge hy ha hai hi h hs hl hr hz (by rw [hi_iff ht.2.2,p.getVert_length,hv];simp)
    · exact strongBridge ht hy ha he hai hi h hs hl hr hz
end
end MVThreshold

open MVThreshold MVBlossoms
theorem solution {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching)
    (t : ℕ) (ht : IsEligible M t) :
    -- Statement 1
    (∀ v : V, tenacity M v = (t : ℕ∞) → ∀ (f : V) (p : G.Walk f v), IsMaxLevelPath M p →
      ∃ a b : V, s(a, b) ∈ p.edges ∧ IsBridge M a b ∧ edgeTenacity M a b = (t : ℕ∞)) ∧
    -- Statement 2
    (∀ v : V, tenacity M v = (t : ℕ∞) → ∃ b : V, baseSet M v = {b}) ∧
    -- Statement 3
    (∀ v : V, tenacity M v = (t : ℕ∞) → ∀ b : V, IsBase M v b → ∀ (f : V) (p : G.Walk f v),
      (IsEvenLevelPath M p → ∃ (p₁ : G.Walk f b) (q : G.Walk b v), p = p₁.append q ∧
        IsEvenLevelPath M p₁ ∧ IsEvenLevelFromPath M q ∧
        ∀ x ∈ q.support, x ∈ blossom M b t ∨ x = b) ∧
      (IsOddLevelPath M p → ∃ (p₁ : G.Walk f b) (q : G.Walk b v), p = p₁.append q ∧
        IsEvenLevelPath M p₁ ∧ IsOddLevelFromPath M q ∧
        ∀ x ∈ q.support, x ∈ blossom M b t ∨ x = b)) ∧
    -- Statement 4
    ((∀ b b' : V, IsBlossomBase M b t → IsBlossomBase M b' t → b ≠ b' →
        Disjoint (blossom M b t) (blossom M b' t)) ∧
      IsLaminar (blossomsUpTo M t)) ∧
    -- Statement 5
    (∀ (u f : V) (p : G.Walk f u), IsEvenLevelPath M p → ∀ w ∈ p.support,
      tenacity M w = (t : ℕ∞) → ∀ b : V, IsBase M w b →
        b ∈ p.support ∧ IsBFSHonestWrt M p w b) := by
  refine ⟨fun v hv f p hp => bridge hM ht hv p hp,
    fun v hv => levelBase hM ht hv, ?_,
    ⟨fun b b' => bl_disjoint hM ht, laminar hM t⟩, fun u f p hp w hw hv b hb =>
      honesty hM ht p hp hw hv hb⟩
  intro v hv b hb f p
  constructor
  · intro hp
    obtain ⟨p₁,q,he,h₁,h₂,_,hm⟩ := decompose hM ht hv hb p (Or.inl hp)
    exact ⟨p₁,q,he,h₁,h₂ hp.2.1,hm⟩
  · intro hp
    obtain ⟨p₁,q,he,h₁,_,h₂,hm⟩ := decompose hM ht hv hb p (Or.inr hp)
    exact ⟨p₁,q,he,h₁,h₂ hp.2.1,hm⟩
