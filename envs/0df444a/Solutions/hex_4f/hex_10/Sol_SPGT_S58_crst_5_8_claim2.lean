-- Prove2me | solution 1 for SPGT.S58.crst_5_8_claim2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:54:10.448656+00:00
-- url     : https://prove2.me/submissions/083a2d6a-347b-49a8-b5f5-901e3c20749c

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section general
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem head_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem last_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem ip_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), last_iff hnd hi, head_iff hnd' hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := ip_append (ip_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  ip_append h (ip_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_even {G : SimpleGraph V} (hG : IsBerge G) {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hq.1
  have h1 := SPGT.RR.IP_of_isInducedPath hp d
  have h2 := SPGT.RR.IP_of_isInducedPath hq d
  have hh := SPGT.RR.hole_of_append h1 h2 (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega)]
      intro he
      have hm : q[j] ∈ q := List.getElem_mem _
      rw [← he] at hm
      exact hd _ (List.getElem_mem _) hm)
    (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff hp.2.1, head_iff hq.2.1,
        head_iff hp.2.1, last_iff hq.2.1]
      omega) (by omega)
  have := hh.even hG.1
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
theorem mem_interior {l : List V} (hnd : l.Nodup) {v : V} :
    v ∈ l.tail.dropLast ↔ v ∈ l ∧ l.head? ≠ some v ∧ l.getLast? ≠ some v := by
  rcases l with _ | ⟨x, t⟩
  · simp
  · simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq, List.mem_cons]
    rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
    · subst ht; simp [eq_comm]
    · rw [List.concat_eq_append] at ht
      subst ht
      have hl : (x :: (m ++ [y])).getLast? = some y := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [hl]
      simp only [List.dropLast_concat, Option.some.injEq]
      rw [List.nodup_cons, List.nodup_append] at hnd
      simp only [List.mem_append, List.mem_singleton, not_or] at hnd
      constructor
      · intro hv
        refine ⟨Or.inr (List.mem_append_left _ hv), ?_, ?_⟩
        · rintro rfl; exact hnd.1.1 hv
        · rintro rfl; exact hnd.2.2.2 _ hv _ (by simp) rfl
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1.symm h2
        · rw [List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact h1
          · simp at h1; exact absurd h1.symm h3
theorem mem_split {l : List V} {v : V} (hv : v ∈ l) :
    l.head? = some v ∨ l.getLast? = some v ∨ v ∈ l.tail.dropLast := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · rcases List.mem_cons.mp hv with rfl | hv'
    · left; rfl
    · right
      rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
      · subst ht; simp at hv'
      · rw [List.concat_eq_append] at ht
        subst ht
        rw [List.mem_append] at hv'
        rcases hv' with h | h
        · right; simpa using h
        · left; simp at h; subst h
          rw [← List.cons_append, List.getLast?_append]; simp
end general
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section app
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem rev (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) : R b a = (R a b).reverse :=
  (hR.1 a b h).2
theorem mem_rev (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) {x : V} :
    x ∈ R b a ↔ x ∈ R a b := by
  rw [rev hR h, List.mem_reverse]
theorem rung_ip (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) : IsInducedPath G (R a b) :=
  (hR.1 a b h).1
theorem rung_ne (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) : R a b ≠ [] :=
  (hR.1 a b h).1.1
theorem same_edge (hR : IsAppearance J G R) {a b c d : W} (h1 : J.Adj a b) (h2 : J.Adj c d)
    {x : V} (hx1 : x ∈ R a b) (hx2 : x ∈ R c d) : s(a, b) = s(c, d) := by
  by_contra hne
  exact hR.2.1 a b c d h1 h2 hne x hx1 hx2
theorem sym2_cases {a b c d : W} (h : s(a, b) = s(c, d)) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Sym2.eq_iff.mp h
theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l := List.mem_of_head? h
theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h
theorem memN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R u ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨w, huw, hh⟩
    by_cases hvw : v = w
    · subst hvw; exact hh
    · exfalso
      have hne : s(u, v) ≠ s(u, w) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
        · exact hvw h
        · exact huw.ne h
      exact hR.2.1 u v u w huv huw hne z hz (List.mem_of_head? hh)
  · intro hh; exact ⟨v, huv, hh⟩
theorem memN' (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) :
    z ∈ appN J R v ↔ (R u v).getLast? = some z := by
  have hz' : z ∈ R v u := (mem_rev hR huv).mpr hz
  rw [memN hR huv.symm hz', rev hR huv, List.head?_reverse]
theorem headN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (h : (R u v).head? = some z) : z ∈ appN J R u := ⟨v, huv, h⟩
theorem lastN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (h : (R u v).getLast? = some z) : z ∈ appN J R v :=
  (memN' hR huv (mem_of_last h)).mpr h
theorem appN_end (hR : IsAppearance J G R) {a b c : W} (hab : J.Adj a b) {x : V}
    (hx : x ∈ R a b) (hc : x ∈ appN J R c) : c = a ∨ c = b := by
  obtain ⟨d, hcd, hh⟩ := hc
  rcases sym2_cases (same_edge hR hcd hab (mem_of_head hh) hx) with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1
theorem appN_mem (hR : IsAppearance J G R) {c : W} {x : V} (hc : x ∈ appN J R c) :
    ∃ d, J.Adj c d ∧ x ∈ R c d ∧ (R c d).head? = some x := by
  obtain ⟨d, hcd, hh⟩ := hc
  exact ⟨d, hcd, mem_of_head hh, hh⟩
theorem appVerts_of (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) {x : V}
    (hx : x ∈ R a b) : x ∈ appVerts J R := ⟨a, b, hab, hx⟩
theorem adj_cross (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {x y : V} (hx : x ∈ R a b) (hy : y ∈ R c d) (hxy : G.Adj x y) :
    ∃ t, (t = a ∨ t = b) ∧ (t = c ∨ t = d) ∧ x ∈ appN J R t ∧ y ∈ appN J R t := by
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := by rintro rfl; exact hne rfl
    have := (hR.2.2.2.1 a b d hab hcd hbd x hx y hy).mp hxy
    exact ⟨a, Or.inl rfl, Or.inl rfl, headN hR hab this.1, headN hR hcd this.2⟩
  by_cases had : a = d
  · subst had
    have hy' : y ∈ R a c := (mem_rev hR hcd).mpr hy
    have hbc : b ≠ c := by rintro rfl; exact hne Sym2.eq_swap
    have := (hR.2.2.2.1 a b c hab hcd.symm hbc x hx y hy').mp hxy
    exact ⟨a, Or.inl rfl, Or.inr rfl, headN hR hab this.1, headN hR hcd.symm this.2⟩
  by_cases hbc : b = c
  · subst hbc
    have hx' : x ∈ R b a := (mem_rev hR hab).mpr hx
    have had' : a ≠ d := had
    have := (hR.2.2.2.1 b a d hab.symm hcd had' x hx' y hy).mp hxy
    exact ⟨b, Or.inr rfl, Or.inl rfl, headN hR hab.symm this.1, headN hR hcd this.2⟩
  by_cases hbd : b = d
  · subst hbd
    have hx' : x ∈ R b a := (mem_rev hR hab).mpr hx
    have hy' : y ∈ R b c := (mem_rev hR hcd).mpr hy
    have hac' : a ≠ c := hac
    have := (hR.2.2.2.1 b a c hab.symm hcd.symm hac' x hx' y hy').mp hxy
    exact ⟨b, Or.inr rfl, Or.inr rfl, headN hR hab.symm this.1, headN hR hcd.symm this.2⟩
  exact absurd hxy (hR.2.2.1 a b c d hab hcd hac had hbc hbd x hx y hy)
theorem adjN (hR : IsAppearance J G R) {t : W} {x y : V} (hx : x ∈ appN J R t)
    (hy : y ∈ appN J R t) (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨a, hta, hxa⟩ := hx
  obtain ⟨b, htb, hyb⟩ := hy
  have hab : a ≠ b := by rintro rfl; rw [hxa] at hyb; exact hxy (Option.some_inj.mp hyb)
  exact (hR.2.2.2.1 t a b hta htb hab x (mem_of_head hxa) y (mem_of_head hyb)).mpr ⟨hxa, hyb⟩
theorem nadj_disj (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) {x y : V} (hx : x ∈ R a b)
    (hy : y ∈ R c d) : ¬ G.Adj x y :=
  hR.2.2.1 a b c d hab hcd h1 h2 h3 h4 x hx y hy
end app
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section chain
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
def Trk (J : SimpleGraph W) (T : List W) : Prop :=
  T.Nodup ∧ ∀ i (h : i + 1 < T.length), J.Adj T[i] T[i+1]
def chain (R : W → W → List V) : List W → List V
  | a :: b :: t => R a b ++ chain R (b :: t)
  | _ => []
theorem chain_cons2 (a b : W) (t : List W) : chain R (a :: b :: t) = R a b ++ chain R (b :: t) := rfl
theorem chain_single (a : W) : chain R [a] = [] := rfl
theorem Trk.tail {a : W} {t : List W} (h : Trk J (a :: t)) : Trk J t := by
  refine ⟨(List.nodup_cons.mp h.1).2, ?_⟩
  intro i hi
  have := h.2 (i + 1) (by simp; omega)
  simpa using this
theorem Trk.adj01 {a b : W} {t : List W} (h : Trk J (a :: b :: t)) : J.Adj a b := by
  have := h.2 0 (by simp)
  simpa using this
theorem Trk.notmem {a : W} {t : List W} (h : Trk J (a :: t)) : a ∉ t :=
  (List.nodup_cons.mp h.1).1
theorem Trk.cons {a : W} {t : List W} (h : Trk J t) (ha : a ∉ t)
    (hadj : ∀ b, t.head? = some b → J.Adj a b) : Trk J (a :: t) := by
  refine ⟨List.nodup_cons.mpr ⟨ha, h.1⟩, ?_⟩
  intro i hi
  rcases i with _ | i
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    apply hadj
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  · simp only [List.getElem_cons_succ]
    exact h.2 i (by simp at hi; omega)
theorem chain_mem (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → ∀ y ∈ chain R T,
    ∃ c d, c ∈ T ∧ d ∈ T ∧ J.Adj c d ∧ y ∈ R c d
  | [], _, y, hy => by simp [chain] at hy
  | [a], _, y, hy => by simp [chain] at hy
  | a :: b :: t, hT, y, hy => by
    rw [chain_cons2, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ⟨a, b, by simp, by simp, hT.adj01, hy⟩
    · obtain ⟨c, d, hc, hd, hcd, hy⟩ := chain_mem hR (b :: t) hT.tail y hy
      exact ⟨c, d, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ hd, hcd, hy⟩
theorem chain_ne (hR : IsAppearance J G R) (a b : W) (t : List W) (hT : Trk J (a :: b :: t)) :
    chain R (a :: b :: t) ≠ [] := by
  rw [chain_cons2]; simp [rung_ne hR hT.adj01]
theorem chain_head (hR : IsAppearance J G R) (a b : W) (t : List W) (hT : Trk J (a :: b :: t)) :
    (chain R (a :: b :: t)).head? = (R a b).head? := by
  rw [chain_cons2, List.head?_append_of_ne_nil _ (rung_ne hR hT.adj01)]
theorem chain_N_head (hR : IsAppearance J G R) (b : W) (t : List W) (hT : Trk J (b :: t))
    (y : V) (hy : y ∈ chain R (b :: t)) (hyN : y ∈ appN J R b) :
    (chain R (b :: t)).head? = some y := by
  rcases t with _ | ⟨c, t⟩
  · simp [chain] at hy
  rw [chain_head hR b c t hT]
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · exact (memN hR hT.adj01 hy).mp hyN
  · exfalso
    obtain ⟨e, f, he, hf, hef, hy⟩ := chain_mem hR (c :: t) hT.tail y hy
    rcases appN_end hR hef hy hyN with rfl | rfl
    · exact hT.notmem he
    · exact hT.notmem hf
theorem chain_N_last (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → ∀ (z : W),
    T.getLast? = some z → ∀ y ∈ chain R T, y ∈ appN J R z → (chain R T).getLast? = some y
  | [], _, _, _, y, hy, _ => by simp [chain] at hy
  | [a], _, _, _, y, hy, _ => by simp [chain] at hy
  | a :: b :: t, hT, z, hz, y, hy, hyN => by
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil] at hy ⊢
      simp at hz; subst hz
      exact (memN' hR hT.adj01 hy).mp hyN
    · have hz' : (b :: c :: t).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hz; exact hz
      have hzm : z ∈ c :: t := by
        rw [List.getLast?_cons_cons] at hz'; exact mem_of_last hz'
      have hza : z ≠ a := by
        rintro rfl; exact hT.notmem (List.mem_cons_of_mem _ hzm)
      have hzb : z ≠ b := by
        rintro rfl; exact hT.tail.notmem hzm
      rw [chain_cons2, List.mem_append] at hy
      rw [chain_cons2, List.getLast?_append_of_ne_nil _ (chain_ne hR b c t hT.tail)]
      rcases hy with hy | hy
      · rcases appN_end hR hT.adj01 hy hyN with h | h
        · exact absurd h hza
        · exact absurd h hzb
      · exact chain_N_last hR (b :: c :: t) hT.tail z hz' y hy hyN
theorem chain_head_N (hR : IsAppearance J G R) (a b : W) (t : List W) (hT : Trk J (a :: b :: t))
    (y : V) (hy : (chain R (a :: b :: t)).head? = some y) : y ∈ appN J R a := by
  rw [chain_head hR a b t hT] at hy
  exact headN hR hT.adj01 hy
theorem chain_last_N (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → ∀ (z : W),
    T.getLast? = some z → ∀ y, (chain R T).getLast? = some y → y ∈ appN J R z
  | [], _, _, _, y, hy => by simp [chain] at hy
  | [a], _, _, _, y, hy => by simp [chain] at hy
  | a :: b :: t, hT, z, hz, y, hy => by
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil] at hy
      simp at hz; subst hz
      exact lastN hR hT.adj01 hy
    · have hz' : (b :: c :: t).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hz; exact hz
      rw [chain_cons2, List.getLast?_append_of_ne_nil _ (chain_ne hR b c t hT.tail)] at hy
      exact chain_last_N hR (b :: c :: t) hT.tail z hz' y hy
theorem chain_ip (hR : IsAppearance J G R) : ∀ (T : List W), Trk J T → 2 ≤ T.length →
    IsInducedPath G (chain R T)
  | [], _, h => by simp at h
  | [a], _, h => by simp at h
  | a :: b :: t, hT, _ => by
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil]
      exact rung_ip hR hT.adj01
    rw [chain_cons2]
    have hab := hT.adj01
    have ih := chain_ip hR (b :: c :: t) hT.tail (by simp)
    have hdis : ∀ x ∈ R a b, ∀ c' d', c' ∈ b :: c :: t → d' ∈ b :: c :: t → J.Adj c' d' →
        s(a, b) ≠ s(c', d') := by
      intro x _ c' d' hc hd _ he
      rcases sym2_cases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · subst h1; exact hT.notmem hc
      · subst h1; exact hT.notmem hd
    apply ip_append (rung_ip hR hab) ih
    · intro x hx hx'
      obtain ⟨c', d', hc, hd, hcd, hx'⟩ := chain_mem hR _ hT.tail x hx'
      exact hdis x hx c' d' hc hd hcd (same_edge hR hab hcd hx hx')
    · intro x hx y hy
      obtain ⟨c', d', hc, hd, hcd, hy'⟩ := chain_mem hR _ hT.tail y hy
      constructor
      · intro hxy
        obtain ⟨t0, ht1, ht2, hxN, hyN⟩ :=
          adj_cross hR hab hcd (hdis x hx c' d' hc hd hcd) hx hy' hxy
        have ht0 : t0 = b := by
          rcases ht1 with rfl | rfl
          · rcases ht2 with rfl | rfl
            · exact absurd hc hT.notmem
            · exact absurd hd hT.notmem
          · rfl
        subst ht0
        exact ⟨(memN' hR hab hx).mp hxN, chain_N_head hR t0 (c :: t) hT.tail y hy hyN⟩
      · rintro ⟨h1, h2⟩
        have hxN := lastN hR hab h1
        have hyN := chain_head_N hR b c t hT.tail y h2
        apply adjN hR hxN hyN
        rintro rfl
        obtain ⟨c', d', hc, hd, hcd, hy'⟩ := chain_mem hR _ hT.tail x hy
        exact hdis x hx c' d' hc hd hcd (same_edge hR hab hcd hx hy')
theorem chain_len (hR : IsAppearance J G R) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) :
    ∀ (T : List W), Trk J T → ∀ a z, T.head? = some a → T.getLast? = some z → 2 ≤ T.length →
      ((chain R T).length : ZMod 2) = col a + col z
  | [], _, _, _, _, _, h => by simp at h
  | [a], _, _, _, _, _, h => by simp at h
  | a :: b :: t, hT, a', z, ha, hz, _ => by
    simp at ha; subst ha
    rcases t with _ | ⟨c, t⟩
    · simp only [chain_cons2, chain_single, List.append_nil]
      simp at hz; subst hz
      exact (hcol _ _ hT.adj01).symm
    · have hz' : (b :: c :: t).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hz; exact hz
      rw [chain_cons2, List.length_append, Nat.cast_add,
        chain_len hR col hcol (b :: c :: t) hT.tail b z rfl hz' (by simp),
        ← hcol _ _ hT.adj01]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination (col b) * h2
end chain
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section jp
theorem walk_shortcut {W : Type*} (B : SimpleGraph W) {u v : W} (w : B.Walk u v)
    (hw : w.length = B.dist u v) (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ B.Adj (w.getVert i) (w.getVert j) := by
  intro h
  have := B.dist_le ((w.take i).append (SimpleGraph.Walk.cons h (w.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega
theorem path_of_reach {V : Type*} (H : SimpleGraph V) (X : Set V) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hr : (H.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : (w.support.map Subtype.val).length = w.length + 1 := by simp
  have hget : ∀ (i : ℕ) (hi : i < (w.support.map Subtype.val).length),
      (w.support.map Subtype.val)[i] = (w.getVert i).val := by
    intro i hi
    rw [List.getElem_map, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
  refine ⟨w.support.map Subtype.val, ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.Nodup.map Subtype.val_injective (w.isPath_of_length_eq_dist hw).support_nodup
  · intro i j
    simp only [List.get_eq_getElem]
    rw [hget i.1 i.2, hget j.1 j.2]
    have hi : i.1 < w.length + 1 := hlen ▸ i.2
    have hj : j.1 < w.length + 1 := hlen ▸ j.2
    constructor
    · intro hadj
      have hadj' : (H.induce X).Adj (w.getVert i.1) (w.getVert j.1) := hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact walk_shortcut _ w hw i.1 j.1 (by omega) (by omega) hadj'
      · rw [h] at hadj'; exact (H.induce X).irrefl hadj'
      · exact walk_shortcut _ w hw j.1 i.1 (by omega) (by omega) hadj'.symm
    · rintro (h | h)
      · have := w.adj_getVert_succ (i := i.1) (by omega)
        rw [h] at this; exact this
      · have := w.adj_getVert_succ (i := j.1) (by omega)
        rw [h] at this; exact this.symm
  · cases w <;> simp
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega), hget _ (by omega)]
    simp
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact a.2
theorem two_le_of_ne {W : Type*} {T : List W} {a b : W} (ha : T.head? = some a) (hb : T.getLast? = some b)
    (hab : a ≠ b) : 2 ≤ T.length := by
  rcases T with _ | ⟨x, t⟩
  · simp at ha
  rcases t with _ | ⟨y, t⟩
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem jpath {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (S : Finset W) (hS : S.card ≤ 2) {a b : W} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ T, Trk J T ∧ T.head? = some a ∧ T.getLast? = some b ∧ ∀ z ∈ T, z ∉ S := by
  have hc := hJ.2 S hS
  have ha' : a ∈ ((↑S : Set W)ᶜ) := by simpa using ha
  have hb' : b ∈ ((↑S : Set W)ᶜ) := by simpa using hb
  obtain ⟨p, hp, hpa, hpb, hpS⟩ := path_of_reach J _ ha' hb' (hc.preconnected ⟨a, ha'⟩ ⟨b, hb'⟩)
  refine ⟨p, ⟨hp.2.1, ?_⟩, hpa, hpb, fun z hz => by simpa using hpS z hz⟩
  intro i hi
  have := (hp.2.2 ⟨i, by omega⟩ ⟨i+1, hi⟩).2 (Or.inl rfl)
  simpa using this
end jp
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section hole
variable {V : Type*} {G : SimpleGraph V}
theorem ip_head_adj {a : V} {l : List V} (h : IsInducedPath G (a :: l)) {y : V} (hy : y ∈ l) :
    G.Adj a y ↔ l.head? = some y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hnd : l.Nodup := (List.nodup_cons.mp h.2.1).2
  have := h.2.2 ⟨0, by simp⟩ ⟨i + 1, by simp; omega⟩
  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at this
  rw [this, head_iff hnd hi]
  omega
theorem hole_glue (hG : IsBerge G) {s r c : V} {M C' : List V}
    (hM : IsInducedPath G (s :: M)) (hC : IsInducedPath G (s :: C')) (hC' : C' ≠ [])
    (hr : M.getLast? = some r) (hc : C'.getLast? = some c)
    (hd : ∀ x ∈ M, x ∉ C')
    (hadj : ∀ x ∈ M, ∀ y ∈ C', G.Adj x y ↔ x = r ∧ y = c)
    (h4 : 4 ≤ M.length + 1 + C'.length) : Even (M.length + 1 + C'.length) := by
  have hsC : s ∉ C' := (List.nodup_cons.mp hC.2.1).1
  have hsM : s ∉ M := (List.nodup_cons.mp hM.2.1).1
  have hM0 : M ≠ [] := by rintro rfl; simp at hr
  have hrM : r ∈ M := mem_of_last hr
  have key := hole_even hG hM (ip_reverse (ip_drop hC (t := 1) (by simp; exact List.length_pos_iff.mpr hC')))
  simp only [List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_reverse] at key
  have e : M.length + 1 + C'.length = M.length + 1 + C'.length := rfl
  apply key
  · intro x hx hx'
    rw [List.mem_reverse] at hx'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hsC hx'
    · exact hd x hx hx'
  · intro x hx y hy
    rw [List.mem_reverse] at hy
    rw [List.getLast?_cons, List.head?_reverse, List.getLast?_reverse, hc]
    rw [hr]
    simp only [Option.getD_some]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ip_head_adj hC hy]
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · intro h; exact Or.inr ⟨by trivial, h⟩
      · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact absurd (h1 ▸ hrM) hsM
        · exact h2
    · rw [hadj x hx y hy]
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, h2.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
        · exact ⟨h1.symm, h2.symm⟩
        · exact absurd (h1 ▸ hx) hsM
  · simpa using h4
end hole
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section cf
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem cf_notmem (hR : IsAppearance J G R) {u v w : W} {t : List W} (huv : J.Adj u v)
    (huw : J.Adj u w) (hwv : w ≠ v) (hT : Trk J (w :: t)) (hu : u ∉ w :: t) :
    ∀ y ∈ chain R (u :: w :: t), y ∉ R u v := by
  intro y hy hy'
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · rcases sym2_cases (same_edge hR huw huv hy hy') with ⟨-, h⟩ | ⟨h1, -⟩
    · exact hwv h
    · exact huv.ne h1
  · obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hT y hy
    rcases sym2_cases (same_edge hR hcd huv hyc hy') with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hu hc
    · exact hu hd
theorem cf_N (hR : IsAppearance J G R) {u w : W} {t : List W}
    (huw : J.Adj u w) (hT : Trk J (w :: t)) (hu : u ∉ w :: t) :
    ∀ y ∈ chain R (u :: w :: t), y ∈ appN J R u → (R u w).head? = some y := by
  intro y hy hyN
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · exact (memN hR huw hy).mp hyN
  · exfalso
    obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hT y hy
    rcases appN_end hR hcd hyc hyN with rfl | rfl
    · exact hu hc
    · exact hu hd
theorem cf_adj (hR : IsAppearance J G R) {u v w : W} {t : List W} (huv : J.Adj u v)
    (huw : J.Adj u w) (hwv : w ≠ v) (hT : Trk J (w :: t)) (hu : u ∉ w :: t)
    (hl : (w :: t).getLast? = some v) :
    ∀ y ∈ chain R (u :: w :: t), ∀ x ∈ R u v, G.Adj x y →
      ((R u v).head? = some x ∧ (R u w).head? = some y) ∨
      ((R u v).getLast? = some x ∧ (chain R (u :: w :: t)).getLast? = some y) := by
  intro y hy x hx hxy
  have hne : ∀ c d, c ∈ w :: t → d ∈ w :: t → s(u, v) ≠ s(c, d) := by
    intro c d hc hd he
    rcases sym2_cases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hu hc
    · exact hu hd
  rw [chain_cons2, List.mem_append] at hy
  rcases hy with hy | hy
  · have hne' : s(u, v) ≠ s(u, w) := by
      intro he
      rcases sym2_cases he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hwv h.symm
      · exact huw.ne h
    obtain ⟨t0, h1, h2, hxN, hyN⟩ := adj_cross hR huv huw hne' hx hy hxy
    have : t0 = u := by
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact h2
        · exact absurd (h1.symm.trans h2) hwv.symm
    subst this
    exact Or.inl ⟨(memN hR huv hx).mp hxN, (memN hR huw hy).mp hyN⟩
  · obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hT y hy
    obtain ⟨t0, h1, h2, hxN, hyN⟩ := adj_cross hR huv hcd (hne c d hc hd) hx hyc hxy
    have : t0 = v := by
      rcases h1 with h1 | h1
      · subst h1; rcases h2 with h2 | h2
        · exact absurd (h2 ▸ hc) hu
        · exact absurd (h2 ▸ hd) hu
      · exact h1
    subst this
    refine Or.inr ⟨(memN' hR huv hx).mp hxN, ?_⟩
    have ht : t ≠ [] := by
      rintro rfl; simp at hl; exact hwv hl
    rcases t with _ | ⟨e, t⟩
    · exact absurd rfl ht
    rw [chain_cons2 u w, List.getLast?_append_of_ne_nil _ (chain_ne hR w e t hT)]
    exact chain_N_last hR _ hT t0 hl y hy hyN
theorem cf_ip (hR : IsAppearance J G R) {u w : W} {t : List W}
    (huw : J.Adj u w) (hT : Trk J (w :: t)) (hu : u ∉ w :: t) :
    Trk J (u :: w :: t) ∧ IsInducedPath G (chain R (u :: w :: t)) := by
  have hT' : Trk J (u :: w :: t) := Trk.cons hT hu (by intro b hb; simp at hb; subst hb; exact huw)
  exact ⟨hT', chain_ip hR _ hT' (by simp)⟩
theorem cf_app (hR : IsAppearance J G R) {T : List W} (hT : Trk J T) :
    ∀ y ∈ chain R T, y ∈ appVerts J R := by
  intro y hy
  obtain ⟨c, d, -, -, hcd, hyc⟩ := chain_mem hR T hT y hy
  exact appVerts_of hR hcd hyc
end cf
end SPGT.S58I
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace SPGT.S58I
section c2
theorem path_ends {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) :
    ∃ p1 pn, P.head? = some p1 ∧ P.getLast? = some pn ∧
      (∀ z ∈ P, z ∉ P.tail → z = p1) ∧ (∀ z ∈ P, z ∉ P.dropLast → z = pn) ∧
      p1 ∉ P.tail ∧ pn ∉ P.dropLast ∧ p1 ∈ P.dropLast ∧ pn ∈ P.tail ∧ p1 ≠ pn := by
  rcases P with _ | ⟨a, t⟩
  · simp at hP2
  obtain ⟨pn, hpn⟩ : ∃ pn, (a :: t).getLast? = some pn := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  have hnd := hP.2.1
  have hdl : a :: t = (a :: t).dropLast ++ [pn] := by
    rw [List.getLast?_eq_some_iff] at hpn
    obtain ⟨ys, hys⟩ := hpn
    rw [hys]; simp
  have hpnm : pn ∈ a :: t := mem_of_last hpn
  have hpn_ndl : pn ∉ (a :: t).dropLast := by
    intro h
    have hnd' := hnd
    rw [hdl, List.nodup_append] at hnd'
    exact hnd'.2.2 pn h pn (by simp) rfl
  have hat : a ∉ t := (List.nodup_cons.mp hnd).1
  have ht : t ≠ [] := by rintro rfl; simp at hP2
  refine ⟨a, pn, rfl, hpn, ?_, ?_, hat, hpn_ndl, ?_, ?_, ?_⟩
  · intro z hz hzt
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd h hzt
  · intro z hz hzd
    rw [hdl] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd h hzd
    · simpa using h
  · rcases t with _ | ⟨b, t⟩
    · exact absurd rfl ht
    · simp
  · simp only [List.tail_cons]
    rcases List.mem_cons.mp hpnm with h | h
    · subst h
      rcases t with _ | ⟨b, t⟩
      · exact absurd rfl ht
      · exfalso; apply hpn_ndl; simp
    · exact h
  · rintro rfl
    rcases t with _ | ⟨b, t⟩
    · exact absurd rfl ht
    · apply hpn_ndl; simp
theorem claim2 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (u v : W) (huv : J.Adj u v) (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appN J R u)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appS R u v) :
    Outcome58 J G R P := by
  classical
  obtain ⟨p1, pn, hp1, hpn, notail, nodl, p1nt, pnnd, p1dl, pntl, p1pn⟩ := path_ends hP hP2
  have hA1 : ∀ z ∈ P.dropLast, ∀ x ∈ appVerts J R, G.Adj z x → x ∈ appN J R u :=
    fun z hz x hx h => h₁ ⟨hx, z, hz, h⟩
  have hA2 : ∀ z ∈ P.tail, ∀ x ∈ appVerts J R, G.Adj z x → x ∈ R u v :=
    fun z hz x hx h => h₂ ⟨hx, z, hz, h⟩
  have hdlP : ∀ z ∈ P.dropLast, z ∈ P := fun z hz => List.dropLast_subset _ hz
  have htlP : ∀ z ∈ P.tail, z ∈ P := fun z hz => List.mem_of_mem_tail hz
  have hsplit : ∀ z ∈ P, z ∈ P.dropLast ∨ z ∈ P.tail := by
    intro z hz
    by_cases h : z ∈ P.tail
    · exact Or.inr h
    · left; rw [notail z hz h]; exact p1dl
  obtain ⟨r1, hr1⟩ : ∃ r1, (R u v).head? = some r1 :=
    ⟨_, List.head?_eq_some_head (rung_ne hR huv)⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, (R u v).getLast? = some r2 :=
    ⟨_, List.getLast?_eq_some_getLast (rung_ne hR huv)⟩
  have hr1N : r1 ∈ appN J R u := headN hR huv hr1
  have hr2N : r2 ∈ appN J R v := lastN hR huv hr2
  have Nu_eq : ∀ x ∈ appN J R u, x ∈ R u v → x = r1 := by
    intro x hx hxR
    have := ((memN hR huv hxR).mp hx).symm.trans hr1
    exact Option.some_inj.mp this
  have hx0 : ∃ x0 ∈ R u v, x0 ≠ r1 ∧ G.Adj pn x0 := by
    by_contra hcon
    apply hnl
    left; refine ⟨u, ?_⟩
    rintro x ⟨hxA, f, hf, hfx⟩
    by_contra hxN
    rcases hsplit f hf with hfd | hft
    · exact hxN (hA1 f hfd x hxA hfx)
    · have hfpn : f = pn := by
        by_contra hne
        have : f ∈ P.dropLast := by
          rcases hsplit f hf with h | h
          · exact h
          · by_contra hnd'
            exact hne (nodl f hf hnd')
        exact hxN (hA1 f this x hxA hfx)
      subst hfpn
      exact hcon ⟨x, hA2 f hft x hxA hfx, fun h => hxN (h ▸ hr1N), hfx⟩
  have hs1 : ∃ s1 ∈ appN J R u, s1 ∉ R u v ∧ G.Adj p1 s1 := by
    by_contra hcon
    apply hnl
    right; refine ⟨u, v, huv, ?_⟩
    rintro x ⟨hxA, f, hf, hfx⟩
    show x ∈ R u v
    by_contra hxR
    by_cases hft : f ∈ P.tail
    · exact hxR (hA2 f hft x hxA hfx)
    · have := notail f hf hft
      subst this
      exact hcon ⟨x, hA1 f p1dl x hxA hfx, hxR, hfx⟩
  obtain ⟨x0, hx0R, hx0r1, hx0adj⟩ := hx0
  obtain ⟨s1, hs1N, hs1R, hs1adj⟩ := hs1
  refine ⟨p1, pn, hp1, hpn, Or.inr ⟨u, v, r1, r2, huv, hr1, hr2, Or.inl ⟨?_, ⟨x0, hx0R, hx0r1, hx0adj⟩, ?_⟩⟩⟩
  rotate_left
  · intro z hz x hxA hxr hzx
    by_cases hzt : z ∈ P.tail
    · by_cases hzd : z ∈ P.dropLast
      · exact absurd (Nu_eq x (hA1 z hzd x hxA hzx) (hA2 z hzt x hxA hzx)) hxr
      · exact Or.inr ⟨nodl z hz hzd, hA2 z hzt x hxA hzx⟩
    · have := notail z hz hzt
      subst this
      exact Or.inl ⟨rfl, hA1 z p1dl x hxA hzx⟩
  intro s2 hs2N hs2r
  by_contra hns2
  have hs2R : s2 ∉ R u v := fun h => hs2r (Nu_eq s2 hs2N h)
  obtain ⟨w, huw, hw⟩ := hs1N
  obtain ⟨w2, huw2, hw2⟩ := hs2N
  have hwv : w ≠ v := by rintro rfl; exact hs1R (mem_of_head hw)
  have hw2v : w2 ≠ v := by rintro rfl; exact hs2R (mem_of_head hw2)
  have hs12 : s1 ≠ s2 := by rintro rfl; exact hns2 hs1adj
  have hww2 : w ≠ w2 := by
    rintro rfl; rw [hw] at hw2; exact hs12 (Option.some_inj.mp hw2)
  have hs1A : s1 ∈ appVerts J R := appVerts_of hR huw (mem_of_head hw)
  have hs2A : s2 ∈ appVerts J R := appVerts_of hR huw2 (mem_of_head hw2)
  have hs1P : s1 ∉ P := fun h => hPd s1 h hs1A
  have hs2P : s2 ∉ P := fun h => hPd s2 h hs2A
  obtain ⟨T1, hT1, hT1h, hT1l, hT1u⟩ := jpath hJ {u} (by simp) (a := w) (b := v)
    (by simpa using huw.ne.symm) (by simpa using huv.ne.symm)
  obtain ⟨T2, hT2, hT2h, hT2l, hT2u⟩ := jpath hJ {u, w} (Finset.card_le_two)
    (a := w2) (b := v) (by simp [huw2.ne.symm, hww2.symm]) (by simp [huv.ne.symm, hwv.symm])
  obtain ⟨t1, rfl⟩ : ∃ t1, T1 = w :: t1 := by
    rw [List.head?_eq_some_iff] at hT1h; exact hT1h
  obtain ⟨t2, rfl⟩ : ∃ t2, T2 = w2 :: t2 := by
    rw [List.head?_eq_some_iff] at hT2h; exact hT2h
  have hu1 : u ∉ w :: t1 := fun h => by simpa using hT1u u h
  have hu2 : u ∉ w2 :: t2 := fun h => by simpa using hT2u u h
  have hw_2 : w ∉ w2 :: t2 := fun h => by simpa using hT2u w h
  set L := R u v with hL
  have hLip : IsInducedPath G L := rung_ip hR huv
  obtain ⟨m, hm, hmx⟩ := List.getElem_of_mem hx0R
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hx0r1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hr1
    rw [← hmx]; exact Option.some_inj.mp hr1
  let Pk : ℕ → Prop := fun k => ∃ h : k < L.length, G.Adj pn L[k]
  have hPm : Pk m := ⟨hm, by rw [hmx]; exact hx0adj⟩
  set j := Nat.findGreatest Pk L.length with hjdef
  have hjm : m ≤ j := Nat.le_findGreatest (by omega) hPm
  have hjP : Pk j := Nat.findGreatest_spec (P := Pk) (m := m) (by omega) hPm
  obtain ⟨hjL, hjadj⟩ := hjP
  have hjmax : ∀ k (hk : k < L.length), G.Adj pn L[k] → k ≤ j := by
    intro k hk hadj
    by_contra hlt
    push Not at hlt
    exact Nat.findGreatest_is_greatest hlt (by omega) ⟨hk, hadj⟩
  set L' := L.drop j with hL'
  have hL'mem : ∀ y ∈ L', ∃ k, j ≤ k ∧ ∃ hk : k < L.length, L[k] = y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [hL', List.length_drop] at hi
    exact ⟨j + i, by omega, by omega, by simp [hL']⟩
  have hL'L : ∀ y ∈ L', y ∈ L := fun y hy => List.mem_of_mem_drop hy
  have hr1L' : r1 ∉ L' := by
    intro h
    obtain ⟨k, hjk, hk, hkr⟩ := hL'mem r1 h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hr1
    have h0 : L[0] = L[k] := (Option.some_inj.mp hr1).trans hkr.symm
    have := (hLip.2.1.getElem_inj_iff).mp h0
    omega
  have hL'ip : IsInducedPath G L' := ip_drop hLip hjL
  have hL'ne : L' ≠ [] := hL'ip.1
  have hL'last : L'.getLast? = some r2 := by
    rw [hL', List.getLast?_drop, if_neg (by omega)]; exact hr2
  have hL'head : L'.head? = some L[j] := by
    rw [hL', List.head?_drop, List.getElem?_eq_getElem hjL]
  have hL'A : ∀ y ∈ L', y ∈ appVerts J R := fun y hy => appVerts_of hR huv (hL'L y hy)
  have hNL' : ∀ s ∈ appN J R u, s ∉ R u v → ∀ x ∈ L', ¬ G.Adj s x := by
    intro s hs hsR x hx hsx
    obtain ⟨w', huw', hw'⟩ := hs
    have hne : s(u, w') ≠ s(u, v) := by
      intro he
      rcases sym2_cases he with ⟨-, h⟩ | ⟨h, -⟩
      · subst h; exact hsR (mem_of_head hw')
      · exact huv.ne h
    obtain ⟨t0, h1, h2, -, hxN⟩ := adj_cross hR huw' huv hne (mem_of_head hw') (hL'L x hx) hsx
    have : t0 = u := by
      rcases h2 with h2 | h2
      · exact h2
      · rcases h1 with h1 | h1
        · exact absurd (h1.symm.trans h2) huv.ne
        · subst h2; exact absurd (mem_of_head (h1 ▸ hw')) hsR
    subst this
    exact hr1L' (Nu_eq x hxN (hL'L x hx) ▸ hx)
  have hM1ip : IsInducedPath G (P ++ L') := by
    apply ip_append hP hL'ip
    · intro x hx hx'; exact hPd x hx (hL'A x hx')
    · intro z hz y hy
      constructor
      · intro hzy
        obtain ⟨k, hjk, hk, rfl⟩ := hL'mem y hy
        have hyR : L[k] ∈ R u v := List.getElem_mem hk
        have hzd : z ∉ P.dropLast := by
          intro hzd
          have := Nu_eq _ (hA1 z hzd _ (hL'A _ hy) hzy) hyR
          exact hr1L' (this ▸ hy)
        have := nodl z hz hzd
        subst this
        have := hjmax k hk hzy
        have hkj : k = j := by omega
        subst hkj
        exact ⟨hpn, hL'head⟩
      · rintro ⟨h1, h2⟩
        rw [hpn] at h1
        rw [hL'head] at h2
        rw [← Option.some_inj.mp h1, ← Option.some_inj.mp h2]
        exact hjadj
  have hM1last : (P ++ L').getLast? = some r2 := by
    rw [List.getLast?_append_of_ne_nil _ hL'ne]; exact hL'last
  have hM1head : (P ++ L').head? = some p1 := by
    rw [List.head?_append_of_ne_nil _ hP.1]; exact hp1
  have hQip : IsInducedPath G (s1 :: (P ++ L')) := by
    apply ip_cons hM1ip
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact hs1P h
      · exact hs1R (hL'L s1 h)
    · intro x hx
      rw [hM1head]
      rcases List.mem_append.mp hx with hx | hx
      · constructor
        · intro hsx
          by_cases hxt : x ∈ P.tail
          · exact absurd (hA2 x hxt s1 hs1A hsx.symm) hs1R
          · rw [notail x hx hxt]
        · intro h; rw [← Option.some_inj.mp h]; exact hs1adj.symm
      · constructor
        · intro hsx; exact absurd hsx (hNL' s1 ⟨w, huw, hw⟩ hs1R x hx)
        · intro h
          have hx1 : p1 = x := Option.some_inj.mp h
          subst hx1
          exact absurd (hL'A _ hx) (hPd _ (mem_of_head hp1))
  have glue : ∀ (w' : W) (t' : List W), J.Adj u w' → w' ≠ v → Trk J (w' :: t') →
      u ∉ w' :: t' → (w' :: t').getLast? = some v →
      ∀ (s : V) (C' : List V), chain R (u :: w' :: t') = s :: C' →
      ∃ c, C'.getLast? = some c ∧ C' ≠ [] ∧ IsInducedPath G (s :: C') ∧
        (∀ x ∈ P ++ L', x ∉ C') ∧
        (∀ x ∈ P ++ L', ∀ y ∈ C', G.Adj x y ↔ x = r2 ∧ y = c) ∧
        ((s :: C').length : ZMod 2) = ((chain R (u :: w :: t1)).length : ZMod 2) := by
    intro w' t' huw' hw'v hT' hu' hl' s C' hC
    have hip := (cf_ip hR huw' hT' hu').2
    have hTT := (cf_ip hR huw' hT' hu').1
    rw [hC] at hip
    have hsC : s ∉ C' := (List.nodup_cons.mp hip.2.1).1
    have hCm : ∀ y ∈ C', y ∈ chain R (u :: w' :: t') := by
      intro y hy; rw [hC]; exact List.mem_cons_of_mem _ hy
    have hshead : (chain R (u :: w' :: t')).head? = some s := by rw [hC]; rfl
    have ht' : t' ≠ [] := by rintro rfl; simp at hl'; exact hw'v hl'
    have hC'ne : C' ≠ [] := by
      rintro rfl
      have := congrArg List.length hC
      rcases t' with _ | ⟨e, t'⟩
      · exact ht' rfl
      rw [chain_cons2, chain_cons2] at this
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      have h1 := List.length_pos_iff.mpr (rung_ne hR huw')
      have h2 := List.length_pos_iff.mpr (rung_ne hR hT'.adj01)
      omega
    obtain ⟨c, hc⟩ : ∃ c, C'.getLast? = some c := ⟨_, List.getLast?_eq_some_getLast hC'ne⟩
    have hcl : (chain R (u :: w' :: t')).getLast? = some c := by
      rw [hC, List.getLast?_cons, hc]; rfl
    have hcN : c ∈ appN J R v := by
      refine chain_last_N hR _ hTT v ?_ c hcl
      rw [List.getLast?_cons_cons]; exact hl'
    have hcR : c ∉ R u v := cf_notmem hR huv huw' hw'v hT' hu' c (mem_of_last hcl)
    refine ⟨c, hc, hC'ne, hip, ?_, ?_, ?_⟩
    · intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx
      · exact hPd x hx (cf_app hR hTT x (hCm x hx'))
      · exact cf_notmem hR huv huw' hw'v hT' hu' x (hCm x hx') (hL'L x hx)
    · intro x hx y hy
      have hyC := hCm y hy
      have hyA := cf_app hR hTT y hyC
      rcases List.mem_append.mp hx with hx | hx
      · constructor
        · intro hxy
          exfalso
          rcases hsplit x hx with hxd | hxt
          · have hyN := hA1 x hxd y hyA hxy
            have := cf_N hR huw' hT' hu' y hyC hyN
            rw [← chain_head hR u w' t' hTT, hshead] at this
            rw [← Option.some_inj.mp this] at hy
            exact hsC hy
          · exact cf_notmem hR huv huw' hw'v hT' hu' y hyC (hA2 x hxt y hyA hxy)
        · rintro ⟨rfl, -⟩
          exact absurd (appVerts_of hR huv (mem_of_last hr2)) (hPd _ hx)
      · constructor
        · intro hxy
          rcases cf_adj hR huv huw' hw'v hT' hu' hl' y hyC x (hL'L x hx) hxy with
            ⟨h1, -⟩ | ⟨h1, h2⟩
          · rw [hr1] at h1; exact absurd ((Option.some_inj.mp h1) ▸ hx) hr1L'
          · rw [hr2] at h1; rw [hcl] at h2
            exact ⟨(Option.some_inj.mp h1).symm, (Option.some_inj.mp h2).symm⟩
        · rintro ⟨rfl, rfl⟩
          apply adjN hR hr2N hcN
          rintro rfl
          exact hcR (mem_of_last hr2)
    · rw [← hC]
      rw [chain_len hR _ (hR.2.2.2.2.choose_spec) _ hTT u v rfl (by rw [List.getLast?_cons_cons]; exact hl') (by simp)]
      rw [chain_len hR _ (hR.2.2.2.2.choose_spec) _ ((cf_ip hR huw hT1 hu1).1) u v rfl (by rw [List.getLast?_cons_cons]; exact hT1l) (by simp)]
  obtain ⟨C1', hC1⟩ : ∃ C1', chain R (u :: w :: t1) = s1 :: C1' := by
    rw [← List.head?_eq_some_iff, chain_head hR u w t1 (cf_ip hR huw hT1 hu1).1]; exact hw
  obtain ⟨c1, hc1, hC1ne, hC1ip, hd1, hadj1, hlen1⟩ := glue w t1 huw hwv hT1 hu1 hT1l s1 C1' hC1
  have e1 := hole_glue hG hQip hC1ip hC1ne hM1last hc1 hd1 hadj1 (by
    have := List.length_pos_iff.mpr hL'ne
    have := List.length_pos_iff.mpr hC1ne
    simp only [List.length_append]; omega)
  obtain ⟨C2', hC2⟩ : ∃ C2', chain R (u :: w2 :: t2) = s2 :: C2' := by
    rw [← List.head?_eq_some_iff, chain_head hR u w2 t2 (cf_ip hR huw2 (hT2) hu2).1]; exact hw2
  obtain ⟨c2, hc2, hC2ne, hC2ip, hd2, hadj2, hlen2⟩ :=
    glue w2 t2 huw2 hw2v hT2 hu2 hT2l s2 C2' hC2
  have hTT2 := (cf_ip hR huw2 hT2 hu2).1
  have hC2m : ∀ y ∈ C2', y ∈ chain R (u :: w2 :: t2) := by
    intro y hy; rw [hC2]; exact List.mem_cons_of_mem _ hy
  have hs2C : s2 ∉ C2' := (List.nodup_cons.mp hC2ip.2.1).1
  have hs1C2 : ∀ y ∈ C2', y ≠ s1 ∧ ¬ G.Adj s1 y := by
    intro y hy
    have hyC := hC2m y hy
    obtain ⟨c, d, hc, hd, hcd, hyc⟩ := chain_mem hR _ hTT2 y hyC
    have hwc : w ≠ c := by
      rintro rfl
      rcases List.mem_cons.mp hc with h | h
      · exact huw.ne h.symm
      · exact hw_2 h
    have hwd : w ≠ d := by
      rintro rfl
      rcases List.mem_cons.mp hd with h | h
      · exact huw.ne h.symm
      · exact hw_2 h
    have hne : s(u, w) ≠ s(c, d) := by
      intro he
      rcases sym2_cases he with ⟨-, h⟩ | ⟨-, h⟩
      · exact hwd h
      · exact hwc h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hne (same_edge hR huw hcd (mem_of_head hw) hyc)
    · intro hsy
      obtain ⟨t0, h1, h2, -, hyN⟩ := adj_cross hR huw hcd hne (mem_of_head hw) hyc hsy
      have : t0 = u := by
        rcases h1 with h1 | h1
        · exact h1
        · subst h1; rcases h2 with h2 | h2
          · exact absurd h2 hwc
          · exact absurd h2 hwd
      subst this
      have := cf_N hR huw2 hT2 hu2 y hyC hyN
      rw [hw2] at this
      rw [← Option.some_inj.mp this] at hy
      exact hs2C hy
  have hQ2ip : IsInducedPath G (s2 :: s1 :: (P ++ L')) := by
    apply ip_cons hQip
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hs12 h.symm
      rcases List.mem_append.mp h with h | h
      · exact hs2P h
      · exact hs2R (hL'L s2 h)
    · intro x hx
      simp only [List.head?_cons, Option.some.injEq]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [iff_true]
        exact adjN hR ⟨w2, huw2, hw2⟩ ⟨w, huw, hw⟩ hs12.symm
      rcases List.mem_append.mp hx with hx' | hx'
      · constructor
        · intro hsx
          exfalso
          by_cases hxt : x ∈ P.tail
          · exact hs2R (hA2 x hxt s2 hs2A hsx.symm)
          · rw [notail x hx' hxt] at hsx; exact hns2 hsx.symm
        · rintro rfl; exact absurd hx' hs1P
      · constructor
        · intro hsx; exact absurd hsx (hNL' s2 ⟨w2, huw2, hw2⟩ hs2R x hx')
        · rintro rfl; exact absurd (hL'L s1 hx') hs1R
  have e2 := hole_glue hG (M := s1 :: (P ++ L')) hQ2ip hC2ip hC2ne
    (by rw [List.getLast?_cons, hM1last]) hc2
    (by
      intro x hx hx'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hs1C2 x hx').1 rfl
      · exact hd2 x hx hx')
    (by
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx
      · constructor
        · intro h; exact absurd h (hs1C2 y hy).2
        · rintro ⟨rfl, -⟩; exact absurd (mem_of_last hr2) hs1R
      · exact hadj2 x hx y hy)
    (by simp only [List.length_cons, List.length_append]; omega)
  rw [hC1] at hlen2
  have h12 := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hlen2
  simp only [List.length_cons] at h12 e1 e2
  rw [Nat.even_iff] at e1 e2
  omega
end c2
end SPGT.S58I
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (u v : W) (huv : J.Adj u v) (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appN J R u)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appS R u v) :
    Outcome58 J G R P :=
  SPGT.S58I.claim2 G hG J hJ R hR P hP hP2 hPd hnl u v huv h₁ h₂
