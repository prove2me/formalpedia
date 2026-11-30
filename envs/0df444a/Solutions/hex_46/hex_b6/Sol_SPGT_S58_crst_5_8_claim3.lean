-- Prove2me | solution 1 for SPGT.S58.crst_5_8_claim3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:04:31.561657+00:00
-- url     : https://prove2.me/submissions/481e69b0-9b2f-45ef-8017-e3ea1023d4af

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
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58J
open SPGT.S58I
section jl
variable {W : Type*} {J : SimpleGraph W}
theorem trk_iff {T : List W} : Trk J T ↔ T.Nodup ∧ T.IsChain J.Adj := by
  unfold Trk; rw [List.isChain_iff_getElem]
theorem trk_left {l1 l2 : List W} (h : Trk J (l1 ++ l2)) : Trk J l1 := by
  rw [trk_iff] at h ⊢
  exact ⟨h.1.sublist (List.sublist_append_left _ _), h.2.left_of_append⟩
theorem trk_right {l1 l2 : List W} (h : Trk J (l1 ++ l2)) : Trk J l2 := by
  rw [trk_iff] at h ⊢
  exact ⟨h.1.sublist (List.sublist_append_right _ _), h.2.right_of_append⟩
theorem trk_reverse {l : List W} (h : Trk J l) : Trk J l.reverse := by
  rw [trk_iff] at h ⊢
  refine ⟨List.nodup_reverse.mpr h.1, ?_⟩
  rw [List.isChain_reverse]
  exact h.2.imp (fun a b hab => hab.symm)
theorem trk_join {l1 l2 : List W} {j : W} (h1 : Trk J (l1 ++ [j])) (h2 : Trk J (j :: l2))
    (hd : ∀ x ∈ l1, x ∉ j :: l2) : Trk J (l1 ++ j :: l2) := by
  rw [trk_iff] at h1 h2 ⊢
  refine ⟨?_, List.isChain_split.mpr ⟨h1.2, h2.2⟩⟩
  rw [List.nodup_append]
  refine ⟨(h1.1.sublist (List.sublist_append_left _ _)), h2.1, ?_⟩
  intro a ha b hb hab; subst hab; exact hd a ha hb
theorem trk_adj_mid {pre post : List W} {y z : W} (h : Trk J (pre ++ z :: post))
    (hy : pre.getLast? = some y) : J.Adj y z := by
  rw [trk_iff] at h
  have hc := (List.isChain_split.mp h.2).1
  rw [List.getLast?_eq_some_iff] at hy
  obtain ⟨ys, rfl⟩ := hy
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  simp at hc
  exact hc.2
theorem first_hit (p : W → Prop) : ∀ T : List W, (∃ z ∈ T, p z) →
    ∃ pre z post, T = pre ++ z :: post ∧ p z ∧ ∀ x ∈ pre, ¬ p x
  | [], ⟨z, hz, _⟩ => by simp at hz
  | a :: t, ⟨z, hz, hpz⟩ => by
    classical
    by_cases ha : p a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have : ∃ z ∈ t, p z := by
        rcases List.mem_cons.mp hz with rfl | h
        · exact absurd hpz ha
        · exact ⟨z, h, hpz⟩
      obtain ⟨pre, z', post, h1, h2, h3⟩ := first_hit p t this
      refine ⟨a :: pre, z', post, by simp [h1], h2, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ha
      · exact h3 x h
end jl
end SPGT.S58J
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58J
open SPGT.S58I
section core
variable {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W}
def Out (J : SimpleGraph W) (v1 v2 : W) (α γ s1 : W → Prop) : Prop :=
  ∃ wa wb wc T, α wa ∧ J.Adj v1 wb ∧ ¬ α wb ∧ γ wc ∧ Trk J T ∧ T.head? = some wb ∧
    T.getLast? = some wc ∧ (∀ z ∈ T, z ≠ v1 ∧ z ≠ v2) ∧ (s1 wa → wa ∉ T)
theorem jpath2 (hJ : IsThreeConn J) {x y a b : W} (ha1 : a ≠ x) (ha2 : a ≠ y) (hb1 : b ≠ x)
    (hb2 : b ≠ y) : ∃ T, Trk J T ∧ T.head? = some a ∧ T.getLast? = some b ∧
      ∀ z ∈ T, z ≠ x ∧ z ≠ y := by
  obtain ⟨T, h1, h2, h3, h4⟩ := jpath hJ {x, y} (Finset.card_le_two) (a := a) (b := b)
    (by simp [ha1, ha2]) (by simp [hb1, hb2])
  refine ⟨T, h1, h2, h3, fun z hz => ?_⟩
  have := h4 z hz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
  exact this
theorem nbr_avoid (hJ : IsThreeConn J) {a b w : W} (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) :
    ∃ x, J.Adj a x ∧ x ≠ w := by
  obtain ⟨T, h1, h2, h3, h4⟩ := jpath hJ {w} (by simp) (a := a) (b := b) (by simp [haw])
    (by simp [hbw])
  rcases T with _ | ⟨a', t⟩
  · simp at h2
  simp only [List.head?_cons, Option.some.injEq] at h2
  subst h2
  rcases t with _ | ⟨x, t⟩
  · simp at h3; exact absurd h3 hab
  refine ⟨x, Trk.adj01 h1, ?_⟩
  have := h4 x (by simp)
  simpa using this
theorem head_prefix {pre post : List W} {z : W} :
    (pre ++ z :: post).head? = (pre ++ [z]).head? := by
  cases pre <;> simp
theorem core (hJ : IsThreeConn J) {v1 v2 : W} {α γ s1 s2 : W → Prop} (hne : v1 ≠ v2)
    (hna : ¬ J.Adj v1 v2) (hα : ∀ w, α w → J.Adj v1 w) (hγ : ∀ w, γ w → J.Adj v2 w)
    (hαne : ∃ w, α w) (hγne : ∃ w, γ w)
    (hnl : ∀ w, (∀ u, α u → u = w) → (∀ u, γ u → u = w) → s1 w → s2 w → False)
    (hb : ∃ wb, J.Adj v1 wb ∧ ¬ α wb) :
    Out J v1 v2 α γ s1 ∨ Out J v2 v1 γ α s2 := by
  classical
  obtain ⟨wb, hwb1, hwb2⟩ := hb
  have hwbv2 : wb ≠ v2 := by rintro rfl; exact hna hwb1
  have hwbv1 : wb ≠ v1 := fun h => hwb1.ne h.symm
  have hαv1 : ∀ w, α w → w ≠ v1 := fun w h e => (hα w h).ne e.symm
  have hαv2 : ∀ w, α w → w ≠ v2 := fun w h e => hna (e ▸ hα w h)
  have hγv2 : ∀ w, γ w → w ≠ v2 := fun w h e => (hγ w h).ne e.symm
  have hγv1 : ∀ w, γ w → w ≠ v1 := fun w h e => hna (e ▸ (hγ w h)).symm
  by_cases hA : ∃ wa, α wa ∧ ¬ s1 wa
  · obtain ⟨wa, hwa, hs⟩ := hA
    obtain ⟨wc, hwc⟩ := hγne
    obtain ⟨T, h1, h2, h3, h4⟩ := jpath2 hJ hwbv1 hwbv2 (hγv1 wc hwc) (hγv2 wc hwc)
    exact Or.inl ⟨wa, wb, wc, T, hwa, hwb1, hwb2, hwc, h1, h2, h3, h4, fun h => absurd h hs⟩
  have hC : ∀ wa, α wa → s1 wa := by
    intro wa hwa; by_contra h; exact hA ⟨wa, hwa, h⟩
  by_cases hgood : ∃ wa wc1, α wa ∧ γ wc1 ∧ wc1 ≠ wa
  swap
  · 
    obtain ⟨w, hw⟩ := hαne
    obtain ⟨c, hc⟩ := hγne
    have hcw : c = w := by by_contra h; exact hgood ⟨w, c, hw, hc, h⟩
    subst hcw
    have hαu : ∀ u, α u → u = c := fun u hu => by
      by_contra h; exact hgood ⟨u, c, hu, hc, fun e => h e.symm⟩
    have hγu : ∀ u, γ u → u = c := fun u hu => by
      by_contra h; exact hgood ⟨c, u, hw, hu, h⟩
    have hs2 : ¬ s2 c := fun h => hnl c hαu hγu (hC c hw) h
    obtain ⟨x, hx1, hx2⟩ := nbr_avoid hJ hne.symm (hγv2 c hc).symm (hαv1 c hw).symm
    have hxv1 : x ≠ v1 := by rintro rfl; exact hna hx1.symm
    have hxv2 : x ≠ v2 := fun h => hx1.ne h.symm
    obtain ⟨T, h1, h2, h3, h4⟩ := jpath2 hJ hxv2 hxv1 (hγv2 c hc) (hγv1 c hc)
    exact Or.inr ⟨c, x, c, T, hc, hx1, fun h => hx2 (hγu x h), hw, h1, h2, h3, h4,
      fun h => absurd h hs2⟩
  obtain ⟨wa, wc1, hwa, hwc1, hwc1a⟩ := hgood
  have hwbwa : wb ≠ wa := by rintro rfl; exact hwb2 hwa
  obtain ⟨T0, hT0, hT0h, hT0l, hT0a⟩ := jpath2 hJ hwbv1 hwbwa hne.symm (hαv2 wa hwa).symm
  have hv2T0 : v2 ∈ T0 := List.mem_of_getLast? hT0l
  obtain ⟨pre, q, post, hsplit, hq, hpre⟩ :=
    first_hit (fun x => J.Adj x v2 ∨ x = v2) T0 ⟨v2, hv2T0, Or.inr rfl⟩
  have hqv2 : q ≠ v2 := by
    intro hqe
    rcases List.eq_nil_or_concat pre with hp | ⟨L, y, hp⟩
    · subst hp; rw [hsplit] at hT0h; simp at hT0h; exact hwbv2 (hT0h ▸ hqe)
    · have hy : pre.getLast? = some y := by rw [hp]; simp
      have hadj := trk_adj_mid (hsplit ▸ hT0) hy
      exact hpre y (by rw [hp]; simp) (Or.inl (hqe ▸ hadj))
  have hqa : J.Adj q v2 := by rcases hq with h | h; exact h; exact absurd h hqv2
  set P0 := pre ++ [q] with hP0
  have hP0T : Trk J P0 := trk_left (l2 := post) (by rw [List.append_assoc]; simpa [← hsplit] using hT0)
  have hP0sub : ∀ x ∈ P0, x ∈ T0 := by
    intro x hx; rw [hsplit]; rw [hP0] at hx; simp at hx ⊢; tauto
  have hP0h : P0.head? = some wb := by rw [hP0, ← head_prefix (post := post), ← hsplit]; exact hT0h
  have hP0l : P0.getLast? = some q := by simp [hP0]
  have hP0v : ∀ x ∈ P0, x ≠ v1 ∧ x ≠ v2 := by
    intro x hx
    refine ⟨(hT0a x (hP0sub x hx)).1, ?_⟩
    rw [hP0] at hx
    rcases List.mem_append.mp hx with h | h
    · intro e; exact hpre x h (Or.inr e)
    · simp at h; rw [h]; exact hqv2
  have hP0adj : ∀ x ∈ P0, J.Adj x v2 → x = q := by
    intro x hx hxa
    rw [hP0] at hx
    rcases List.mem_append.mp hx with h | h
    · exact absurd (Or.inl hxa) (hpre x h)
    · simpa using h
  have hP0wa : wa ∉ P0 := fun h => (hT0a wa (hP0sub wa h)).2 rfl
  by_cases hγq : γ q
  · exact Or.inl ⟨wa, wb, q, P0, hwa, hwb1, hwb2, hγq, hP0T, hP0h, hP0l, hP0v, fun _ => hP0wa⟩
  have hP0γ : ∀ x ∈ P0, ¬ γ x := by
    intro x hx hgx
    have := hP0adj x hx (hγ x hgx).symm
    subst this; exact hγq hgx
  by_cases hα0 : ∃ x ∈ P0, α x
  · obtain ⟨x0, hx0, hαx0⟩ := hα0
    obtain ⟨pre2, z, post2, hs2, hz, -⟩ :=
      first_hit α P0.reverse ⟨x0, List.mem_reverse.mpr hx0, hαx0⟩
    have hTr : Trk J (pre2 ++ [z]) :=
      trk_left (l2 := post2) (by rw [List.append_assoc]; simpa [← hs2] using trk_reverse hP0T)
    have hsub : ∀ x ∈ pre2 ++ [z], x ∈ P0 := by
      intro x hx
      have : x ∈ P0.reverse := by rw [hs2]; simp at hx ⊢; tauto
      exact List.mem_reverse.mp this
    have hh : (pre2 ++ [z]).head? = some q := by
      rw [← head_prefix (post := post2), ← hs2, List.head?_reverse]; exact hP0l
    have hl : (pre2 ++ [z]).getLast? = some z := by simp
    refine Or.inr ⟨wc1, q, z, pre2 ++ [z], hwc1, hqa.symm, hγq, hz, hTr, hh, hl,
      fun x hx => ⟨(hP0v x (hsub x hx)).2, (hP0v x (hsub x hx)).1⟩,
      fun _ h => hP0γ wc1 (hsub wc1 h) hwc1⟩
  push Not at hα0
  obtain ⟨u0, hu0⟩ := hαne
  have hqv1 : q ≠ v1 := (hP0v q (by simp [hP0])).1
  obtain ⟨T1, hT1, hT1h, hT1l, hT1a⟩ := jpath2 hJ (hαv1 u0 hu0) (hαv2 u0 hu0) hqv1 hqv2
  have hqP0 : q ∈ P0 := by simp [hP0]
  obtain ⟨preA, j, postA, hsA, hjP, hpreA⟩ :=
    first_hit (fun x => x ∈ P0) T1 ⟨q, List.mem_of_getLast? hT1l, hqP0⟩
  have hseg : Trk J (preA ++ [j]) :=
    trk_left (l2 := postA) (by rw [List.append_assoc]; simpa [← hsA] using hT1)
  have hsegsub : ∀ x ∈ preA ++ [j], x ∈ T1 := by
    intro x hx; rw [hsA]; simp at hx ⊢; tauto
  have hseghead : (preA ++ [j]).head? = some u0 := by
    rw [← head_prefix (post := postA), ← hsA]; exact hT1h
  have hu0seg : u0 ∈ preA ++ [j] := List.mem_of_head? hseghead
  obtain ⟨preB, q', postB, hsB, hUq', hpreB⟩ :=
    first_hit (fun x => α x ∨ γ x) (preA ++ [j]).reverse
      ⟨u0, List.mem_reverse.mpr hu0seg, Or.inl hu0⟩
  have hjU : ¬ (α j ∨ γ j) := by
    rintro (h | h)
    · exact hα0 j hjP h
    · exact hP0γ j hjP h
  have hrev : (preA ++ [j]).reverse = j :: preA.reverse := by simp
  have hpreBne : preB ≠ [] := by
    rintro rfl
    rw [hrev] at hsB; simp at hsB
    exact hjU (hsB.1 ▸ hUq')
  obtain ⟨jj, preB', rfl⟩ := List.exists_cons_of_ne_nil hpreBne
  have hjj : jj = j := by rw [hrev] at hsB; simp at hsB; exact hsB.1.symm
  subst hjj
  set Qt := preB' ++ [q'] with hQt
  have hQ : Trk J (jj :: Qt) := by
    have hr := trk_reverse hseg
    rw [hsB] at hr
    have e : (jj :: preB') ++ q' :: postB = ((jj :: preB') ++ [q']) ++ postB := by simp
    rw [e] at hr
    simpa [hQt] using trk_left hr
  have hQsub : ∀ x ∈ jj :: Qt, x ∈ T1 := by
    intro x hx
    have : x ∈ (preA ++ [jj]).reverse := by rw [hsB]; simp [hQt] at hx ⊢; tauto
    exact hsegsub x (List.mem_reverse.mp this)
  have hQtP0 : ∀ x ∈ Qt, x ∉ P0 := by
    intro x hx hxP
    have hx' : x ∈ (preA ++ [jj]).reverse.tail := by
      rw [hsB]; simp [hQt] at hx ⊢; tauto
    rw [hrev] at hx'
    simp only [List.tail_cons, List.mem_reverse] at hx'
    exact hpreA x hx' hxP
  have hQU : ∀ x ∈ jj :: Qt, (α x ∨ γ x) → x = q' := by
    intro x hx hU
    simp only [hQt, List.mem_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | h | h
    · exact absurd hU hjU
    · exact absurd hU (hpreB x (by simp [h]))
    · simpa using h
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hjP
  have hP0nd : P0.Nodup := hP0T.1
  have hAj : Trk J (A ++ [jj]) :=
    trk_left (l2 := B) (by rw [List.append_assoc]; simpa [← hAB] using hP0T)
  have hjB : Trk J (jj :: B) := trk_right (l1 := A) (by simpa [← hAB] using hP0T)
  have hndAB : (A ++ jj :: B).Nodup := hAB ▸ hP0nd
  have hAjj : jj ∉ A := by
    intro h; rw [List.nodup_append] at hndAB; exact hndAB.2.2 jj h jj (by simp) rfl
  have hBjj : jj ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hndAB).2.1).1
  have hmemA : ∀ x ∈ A, x ∈ P0 := fun x hx => by rw [hAB]; simp [hx]
  have hmemB : ∀ x ∈ B, x ∈ P0 := fun x hx => by rw [hAB]; simp [hx]
  have hO1 : Trk J (A ++ jj :: Qt) := by
    refine trk_join hAj hQ ?_
    intro x hx hx'
    rcases List.mem_cons.mp hx' with h | h
    · exact hAjj (h ▸ hx)
    · exact hQtP0 x h (hmemA x hx)
  have hO2 : Trk J (B.reverse ++ jj :: Qt) := by
    refine trk_join (by simpa using trk_reverse hjB) hQ ?_
    intro x hx hx'
    rw [List.mem_reverse] at hx
    rcases List.mem_cons.mp hx' with h | h
    · exact hBjj (h ▸ hx)
    · exact hQtP0 x h (hmemB x hx)
  have hO1h : (A ++ jj :: Qt).head? = some wb := by
    rw [head_prefix, ← head_prefix (post := B), ← hAB]; exact hP0h
  have hO2h : (B.reverse ++ jj :: Qt).head? = some q := by
    rw [head_prefix]
    have e : B.reverse ++ [jj] = (jj :: B).reverse := by simp
    rw [e, List.head?_reverse]
    have := hP0l
    rw [hAB, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    exact this
  have hQl : (jj :: Qt).getLast? = some q' := by
    have e : jj :: Qt = (jj :: preB') ++ [q'] := by rw [hQt]; rfl
    rw [e]; exact List.getLast?_concat
  have hO1l : (A ++ jj :: Qt).getLast? = some q' := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hQl
  have hO2l : (B.reverse ++ jj :: Qt).getLast? = some q' := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hQl
  have hO1v : ∀ x ∈ A ++ jj :: Qt, (x ≠ v1 ∧ x ≠ v2) ∧ ((α x ∨ γ x) → x = q') := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · refine ⟨hP0v x (hmemA x h), fun hU => ?_⟩
      rcases hU with hU | hU
      · exact absurd hU (hα0 x (hmemA x h))
      · exact absurd hU (hP0γ x (hmemA x h))
    · exact ⟨hT1a x (hQsub x h), hQU x h⟩
  have hO2v : ∀ x ∈ B.reverse ++ jj :: Qt, (x ≠ v1 ∧ x ≠ v2) ∧ ((α x ∨ γ x) → x = q') := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rw [List.mem_reverse] at h
      refine ⟨hP0v x (hmemB x h), fun hU => ?_⟩
      rcases hU with hU | hU
      · exact absurd hU (hα0 x (hmemB x h))
      · exact absurd hU (hP0γ x (hmemB x h))
    · exact ⟨hT1a x (hQsub x h), hQU x h⟩
  have out1 : ∀ x, α x → x ≠ q' → γ q' → Out J v1 v2 α γ s1 := by
    intro x hx hxq hgq
    refine ⟨x, wb, q', _, hx, hwb1, hwb2, hgq, hO1, hO1h, hO1l, fun z hz => (hO1v z hz).1, ?_⟩
    intro _ hxT; exact hxq ((hO1v x hxT).2 (Or.inl hx))
  have out2 : ∀ x, γ x → (x ≠ q' ∨ ¬ s2 x) → α q' → Out J v2 v1 γ α s2 := by
    intro x hx hxq haq
    refine ⟨x, q, q', _, hx, hqa.symm, hγq, haq, hO2, hO2h, hO2l,
      fun z hz => ⟨(hO2v z hz).1.2, (hO2v z hz).1.1⟩, ?_⟩
    intro hs hxT
    rcases hxq with h | h
    · exact h ((hO2v x hxT).2 (Or.inr hx))
    · exact h hs
  by_cases hαq : α q'
  · by_cases hx : ∃ x, γ x ∧ x ≠ q'
    · obtain ⟨x, hx1, hx2⟩ := hx
      exact Or.inr (out2 x hx1 (Or.inl hx2) hαq)
    push Not at hx
    have hγq' : γ q' := by obtain ⟨c, hc⟩ := hγne; exact (hx c hc) ▸ hc
    by_cases hy : ∃ x, α x ∧ x ≠ q'
    · obtain ⟨x, hx1, hx2⟩ := hy
      exact Or.inl (out1 x hx1 hx2 hγq')
    push Not at hy
    have hs2 : ¬ s2 q' := fun h => hnl q' hy hx (hC q' hαq) h
    exact Or.inr (out2 q' hγq' (Or.inr hs2) hαq)
  · have hγq' : γ q' := by rcases hUq' with h | h; exact absurd h hαq; exact h
    obtain ⟨x, hx⟩ := Exists.intro u0 hu0
    exact Or.inl (out1 x hx (fun e => hαq (e ▸ hx)) hγq')
end core
end SPGT.S58J
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58J
open SPGT.S58I
section h3
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem trk_ext {T : List W} {v1 v2 w1 w2 : W} (hT : Trk J T) (hh : T.head? = some w1)
    (hl : T.getLast? = some w2) (hv : ∀ z ∈ T, z ≠ v1 ∧ z ≠ v2) (h1 : J.Adj v1 w1)
    (h2 : J.Adj w2 v2) (hne : v1 ≠ v2) : Trk J (v1 :: (T ++ [v2])) := by
  have hT2 : Trk J (T ++ [v2]) := by
    rw [trk_iff] at hT ⊢
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hT.1, by simp, ?_⟩
      intro a ha b hb hab; simp at hb; subst hb; subst hab; exact (hv a ha).2 rfl
    · rw [List.isChain_append]
      refine ⟨hT.2, by simp, ?_⟩
      intro x hx y hy
      simp at hy; subst hy
      rw [hl] at hx; simp at hx; subst hx; exact h2
  refine Trk.cons hT2 ?_ ?_
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (hv v1 h).1 rfl
    · simp at h; exact hne h
  · intro b hb
    have : (T ++ [v2]).head? = T.head? := by
      rcases T with _ | ⟨x, t⟩
      · simp at hh
      · simp
    rw [this, hh] at hb; simp at hb; subst hb; exact h1
theorem chain_append_two : ∀ (L : List W) (x y : W),
    chain R (L ++ [x, y]) = chain R (L ++ [x]) ++ R x y
  | [], x, y => by simp [chain]
  | [a], x, y => by simp [chain]
  | a :: b :: L, x, y => by
    have e1 : a :: b :: L ++ [x, y] = a :: ((b :: L) ++ [x, y]) := rfl
    have e2 : a :: b :: L ++ [x] = a :: ((b :: L) ++ [x]) := rfl
    have e3 : (b :: L) ++ [x, y] = b :: (L ++ [x, y]) := rfl
    have e4 : (b :: L) ++ [x] = b :: (L ++ [x]) := rfl
    rw [e1, e2, e3, e4, chain_cons2, chain_cons2, ← e3, ← e4, chain_append_two (b :: L) x y]
    simp
theorem chain_ext_head (hR : IsAppearance J G R) {T : List W} {v1 v2 w1 : W}
    (hh : T.head? = some w1) (h1 : J.Adj v1 w1) :
    (chain R (v1 :: (T ++ [v2]))).head? = (R v1 w1).head? := by
  rcases T with _ | ⟨x, t⟩
  · simp at hh
  simp at hh; subst hh
  have e : v1 :: (x :: t ++ [v2]) = v1 :: x :: (t ++ [v2]) := rfl
  rw [e, chain_cons2]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (rung_ne hR h1)
  rw [hl]; simp
theorem chain_ext_last (hR : IsAppearance J G R) {T : List W} {v1 v2 w2 : W}
    (hl : T.getLast? = some w2) (h2 : J.Adj w2 v2) :
    (chain R (v1 :: (T ++ [v2]))).getLast? = (R v2 w2).head? := by
  rw [List.getLast?_eq_some_iff] at hl
  obtain ⟨ys, rfl⟩ := hl
  have e : v1 :: (ys ++ [w2] ++ [v2]) = (v1 :: ys) ++ [w2, v2] := by simp
  rw [e, chain_append_two, rev hR h2.symm, List.getLast?_append_of_ne_nil _ (by
    simpa using rung_ne hR h2.symm), List.getLast?_reverse]
theorem len_one_of {l : List V} (hnd : l.Nodup) {a : V} (hh : l.head? = some a)
    (hl : l.getLast? = some a) : l.length = 1 := by
  rcases l with _ | ⟨x, t⟩
  · simp at hh
  simp at hh; subst hh
  rcases t with _ | ⟨y, t⟩
  · rfl
  exfalso
  have : (x :: y :: t).getLast (by simp) ∈ y :: t := by
    rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
  rw [List.getLast?_eq_some_getLast (by simp)] at hl
  simp only [Option.some.injEq] at hl
  rw [hl] at this
  exact (List.nodup_cons.mp hnd).1 this
theorem last_of_len_one {l : List V} (h : l.length = 1) {a : V} (hh : l.head? = some a) :
    l.getLast? = some a := by
  rcases l with _ | ⟨x, t⟩
  · simp at hh
  rcases t with _ | ⟨y, t⟩
  · simpa using hh
  · simp at h
theorem N_disj (hR : IsAppearance J G R) {v1 v2 : W} (hna : ¬ J.Adj v1 v2) (hne : v1 ≠ v2)
    {x : V} (h1 : x ∈ appN J R v1) (h2 : x ∈ appN J R v2) : False := by
  obtain ⟨d, hd, hxd, -⟩ := appN_mem hR h1
  rcases appN_end hR hd hxd h2 with h | h
  · exact hne h.symm
  · subst h; exact hna hd
def Aset (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V) (v : W) (p : V) (w : W) :
    Prop := J.Adj v w ∧ ∃ a, (R v w).head? = some a ∧ G.Adj p a
variable [Fintype W] [DecidableEq W]
theorem no_out (hG : IsBerge G) (hR : IsAppearance J G R) (hJ : IsThreeConn J) {v1 v2 : W}
    (hne : v1 ≠ v2) (hna : ¬ J.Adj v1 v2) (P : List V) (hP : IsInducedPath G P)
    (hP2 : 2 ≤ P.length) {p1 pn : V} (hh : P.head? = some p1) (hl : P.getLast? = some pn)
    (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hE : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p1 ∧ x ∈ appN J R v1) ∨ (z = pn ∧ x ∈ appN J R v2)) :
    ¬ Out J v1 v2 (Aset J G R v1 p1) (Aset J G R v2 pn) (fun w => (R v1 w).length = 1) := by
  rintro ⟨wa, wb, wc, T, ⟨hwa1, a, ha, hpa⟩, hwb1, hwb2, ⟨hwc1, c, hc, hpc⟩, hT, hTh, hTl, hTv, hs⟩
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have hwav1 : wa ≠ v1 := fun e => hwa1.ne e.symm
  have hwav2 : wa ≠ v2 := by rintro rfl; exact hna hwa1
  have hwcv1 : wc ≠ v1 := by rintro rfl; exact hna hwc1.symm
  have hwcv2 : wc ≠ v2 := fun e => hwc1.ne e.symm
  have haN1 : a ∈ appN J R v1 := headN hR hwa1 ha
  have hcN2 : c ∈ appN J R v2 := headN hR hwc1 hc
  obtain ⟨T1, hT1, hT1h, hT1l, hT1v⟩ := jpath2 hJ hwav1 hwav2 hwcv1 hwcv2
  have hTr1 := trk_ext hT1 hT1h hT1l hT1v hwa1 hwc1.symm hne
  have hTr2 := trk_ext hT hTh hTl hTv hwb1 hwc1.symm hne
  have hlen : ∀ L : List W, 2 ≤ (v1 :: (L ++ [v2])).length := fun L => by simp
  have hhd : ∀ L : List W, (v1 :: (L ++ [v2])).head? = some v1 := fun L => rfl
  have hld : ∀ L : List W, (v1 :: (L ++ [v2])).getLast? = some v2 := fun L => by
    rw [← List.cons_append]; exact List.getLast?_concat
  set C1 := chain R (v1 :: (T1 ++ [v2])) with hC1
  set C2 := chain R (v1 :: (T ++ [v2])) with hC2
  have hC1ip : IsInducedPath G C1 := chain_ip hR _ hTr1 (hlen _)
  have hC2ip : IsInducedPath G C2 := chain_ip hR _ hTr2 (hlen _)
  have hC1h : C1.head? = some a := by rw [hC1, chain_ext_head hR hT1h hwa1, ha]
  have hC1l : C1.getLast? = some c := by rw [hC1, chain_ext_last hR hT1l hwc1.symm, hc]
  obtain ⟨b, hb⟩ : ∃ b, (R v1 wb).head? = some b := by
    obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil (rung_ne hR hwb1); exact ⟨x, by simp [hl]⟩
  have hC2h : C2.head? = some b := by rw [hC2, chain_ext_head hR hTh hwb1, hb]
  have hC2l : C2.getLast? = some c := by rw [hC2, chain_ext_last hR hTl hwc1.symm, hc]
  have hC1app : ∀ y ∈ C1, y ∈ appVerts J R := cf_app hR hTr1
  have hC2app : ∀ y ∈ C2, y ∈ appVerts J R := cf_app hR hTr2
  have hC1N1 : ∀ y ∈ C1, y ∈ appN J R v1 → y = a := by
    intro y hy hyN
    have := chain_N_head hR v1 _ hTr1 y hy hyN
    rw [hC1h] at this; simpa using this.symm
  have hC1N2 : ∀ y ∈ C1, y ∈ appN J R v2 → y = c := by
    intro y hy hyN
    have := chain_N_last hR _ hTr1 v2 (hld _) y hy hyN
    rw [← hC1, hC1l] at this; simpa using this.symm
  have hC2N1 : ∀ y ∈ C2, y ∈ appN J R v1 → y = b := by
    intro y hy hyN
    have := chain_N_head hR v1 _ hTr2 y hy hyN
    rw [hC2h] at this; simpa using this.symm
  have hC2N2 : ∀ y ∈ C2, y ∈ appN J R v2 → y = c := by
    intro y hy hyN
    have := chain_N_last hR _ hTr2 v2 (hld _) y hy hyN
    rw [← hC2, hC2l] at this; simpa using this.symm
  have hac : a ≠ c := fun e => N_disj hR hna hne haN1 (e ▸ hcN2)
  have hp1P : p1 ∈ P := List.mem_of_head? hh
  have hpnP : pn ∈ P := List.mem_of_getLast? hl
  have hev1 : Even (P.length + C1.reverse.length) := by
    refine hole_even hG hP (ip_reverse hC1ip) ?_ ?_ ?_
    · intro x hx hx'
      exact hPd x hx (hC1app x (List.mem_reverse.mp hx'))
    · intro x hx y hy
      rw [List.mem_reverse] at hy
      rw [List.head?_reverse, List.getLast?_reverse, hC1l, hC1h, hh, hl]
      constructor
      · intro hxy
        rcases hE x hx y (hC1app y hy) hxy with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
        · right; exact ⟨rfl, by rw [hC1N1 y hy hN]⟩
        · left; exact ⟨rfl, by rw [hC1N2 y hy hN]⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · simp at h1 h2; subst h1; subst h2; exact hpc
        · simp at h1 h2; subst h1; subst h2; exact hpa
    · have : 2 ≤ C1.length := two_le_of_ne hC1h hC1l hac
      simp; omega
  have hwbwa : wb ≠ wa := by rintro rfl; exact hwb2 ⟨hwa1, a, ha, hpa⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, T ++ [v2] = wb :: t2 := by
    rcases T with _ | ⟨x, t⟩
    · simp at hTh
    · simp at hTh; subst hTh; exact ⟨t ++ [v2], rfl⟩
  have hTr2' : Trk J (v1 :: wb :: t2) := by rw [← ht2]; exact hTr2
  have hv1n : v1 ∉ wb :: t2 := Trk.notmem hTr2'
  have hC2e : C2 = chain R (v1 :: wb :: t2) := by rw [hC2, ht2]
  have haC2 : a ∉ C2 := by
    intro h
    rw [hC2e] at h
    exact cf_notmem hR hwa1 hwb1 hwbwa (Trk.tail hTr2') hv1n a h (List.mem_of_head? ha)
  have hwaT : wa ∈ v1 :: (T ++ [v2]) → wa ∈ T := by
    intro h
    simp at h
    rcases h with h | h | h
    · exact absurd h hwav1
    · exact h
    · exact absurd h hwav2
  have hadjC2 : ∀ y ∈ C2, G.Adj a y ↔ C2.head? = some y := by
    intro y hy
    constructor
    · intro hay
      obtain ⟨c', d', hc', hd', hcd, hycd⟩ := chain_mem hR _ hTr2 y hy
      have hne' : s(v1, wa) ≠ s(c', d') := by
        intro e
        have hyR : y ∈ R v1 wa := by
          rcases sym2_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1; subst h2; exact hycd
          · subst h1; subst h2; exact (mem_rev hR hwa1).mp hycd
        rw [hC2e] at hy
        exact cf_notmem hR hwa1 hwb1 hwbwa (Trk.tail hTr2') hv1n y hy hyR
      obtain ⟨t, ht1, ht2', haN, hyN⟩ :=
        adj_cross hR hwa1 hcd hne' (List.mem_of_head? ha) hycd hay
      rcases ht1 with rfl | rfl
      · rw [hC2N1 y hy hyN]; exact hC2h
      · exfalso
        have hlast : (R v1 t).getLast? = some a := (memN' hR hwa1 (List.mem_of_head? ha)).mp haN
        have h1 := len_one_of (rung_ip hR hwa1).2.1 ha hlast
        apply hs h1
        rcases ht2' with rfl | rfl
        · exact hwaT hc'
        · exact hwaT hd'
    · intro hyh
      rw [hC2h] at hyh; simp at hyh; subst hyh
      refine adjN hR haN1 (headN hR hwb1 hb) ?_
      rintro rfl; exact haC2 (List.mem_of_head? hC2h)
  have hC2'ip : IsInducedPath G (a :: C2) := ip_cons hC2ip haC2 hadjC2
  have hev2 : Even (P.length + (a :: C2).reverse.length) := by
    refine hole_even hG hP (ip_reverse hC2'ip) ?_ ?_ ?_
    · intro x hx hx'
      rw [List.mem_reverse, List.mem_cons] at hx'
      rcases hx' with rfl | hx'
      · exact hPd _ hx (headN hR hwa1 ha |> fun h => by
          obtain ⟨d, hd, hxd, -⟩ := appN_mem hR h; exact appVerts_of hR hd hxd)
      · exact hPd x hx (hC2app x hx')
    · intro x hx y hy
      rw [List.mem_reverse] at hy
      have hlast : (a :: C2).getLast? = some c := by
        rw [List.getLast?_cons, hC2l]; simp
      rw [List.head?_reverse, List.getLast?_reverse, hlast, hh, hl]
      simp only [List.head?_cons]
      constructor
      · intro hxy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rcases hE x hx y (by
              obtain ⟨d, hd, hxd, -⟩ := appN_mem hR haN1; exact appVerts_of hR hd hxd) hxy with
            ⟨rfl, -⟩ | ⟨rfl, hN⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd hN (fun h => N_disj hR hna hne haN1 h)
        · rcases hE x hx y (hC2app y hy') hxy with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
          · exfalso
            have := hC2N1 y hy' hN; subst this
            exact hwb2 ⟨hwb1, y, hb, hxy⟩
          · left; exact ⟨rfl, by rw [hC2N2 y hy' hN]⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · simp at h1 h2; subst h1; subst h2; exact hpc
        · simp at h1 h2; subst h1; subst h2; exact hpa
    · have : 0 < C2.length := List.length_pos_of_mem (List.mem_of_head? hC2h)
      simp; omega
  have hp1 := chain_len hR col hcol _ hTr1 v1 v2 (hhd _) (hld _) (hlen _)
  have hp2 := chain_len hR col hcol _ hTr2 v1 v2 (hhd _) (hld _) (hlen _)
  rw [← hC1] at hp1; rw [← hC2] at hp2
  have e1 := (ZMod.natCast_eq_zero_iff_even).mpr hev1
  have e2 := (ZMod.natCast_eq_zero_iff_even).mpr hev2
  simp only [List.length_reverse, List.length_cons] at e1 e2
  push_cast at e1 e2
  rw [hp1] at e1; rw [hp2] at e2
  have : (1 : ZMod 2) = 0 := by
    have := e2; rw [← e1] at this
    linear_combination this
  exact absurd this (by decide)
end h3
end SPGT.S58J
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace SPGT.S58J
open SPGT.S58I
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
theorem claim3_main {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (v₁ v₂ : W) (hne : v₁ ≠ v₂) (hna : ¬ J.Adj v₁ v₂) (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appN J R v₁)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appN J R v₂) :
    Outcome58 J G R P := by
  classical
  obtain ⟨p1, pn, hh, hl, hnt, hndl, -, -, hp1dl, hpnt, hp1n⟩ := path_ends hP hP2
  have hE : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p1 ∧ x ∈ appN J R v₁) ∨ (z = pn ∧ x ∈ appN J R v₂) := by
    intro z hz x hx hzx
    by_cases hz1 : z = p1
    · subst hz1; exact Or.inl ⟨rfl, h₁ ⟨hx, z, hp1dl, hzx⟩⟩
    · have hzt : z ∈ P.tail := by by_contra h; exact hz1 (hnt z hz h)
      have hN2 := h₂ ⟨hx, z, hzt, hzx⟩
      by_cases hzn : z = pn
      · exact Or.inr ⟨hzn, hN2⟩
      · have hzd : z ∈ P.dropLast := by by_contra h; exact hzn (hndl z hz h)
        exact absurd (N_disj hR hna hne (h₁ ⟨hx, z, hzd, hzx⟩) hN2) id
  have hloc : ∀ v, (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x → x ∈ appN J R v) → False :=
    fun v h => hnl (Or.inl ⟨v, fun x ⟨hx, f, hf, hfx⟩ => h f hf x hx hfx⟩)
  set α := Aset J G R v₁ p1 with hαdef
  set γ := Aset J G R v₂ pn with hγdef
  by_cases hall : (∀ w, J.Adj v₁ w → α w) ∧ (∀ w, J.Adj v₂ w → γ w)
  · refine ⟨p1, pn, hh, hl, Or.inl ⟨Sum.inl v₁, Sum.inl v₂, trivial, trivial, ?_, ?_, ?_, ?_⟩⟩
    · rintro ⟨a, b, hab, h1, h2⟩
      simp only [HOnBranch] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hne rfl
      · exact hna hab
      · exact hna hab.symm
      · exact hne rfl
    · intro x hx
      obtain ⟨d, hd, hdx⟩ := hx
      obtain ⟨-, a, ha, hpa⟩ := hall.1 d hd
      rw [hdx] at ha; simp at ha; subst ha; exact hpa
    · intro x hx
      obtain ⟨d, hd, hdx⟩ := hx
      obtain ⟨-, a, ha, hpa⟩ := hall.2 d hd
      rw [hdx] at ha; simp at ha; subst ha; exact hpa
    · exact hE
  have hαne : ∃ w, α w := by
    by_contra hno
    push Not at hno
    apply hloc v₂
    intro z hz x hx hzx
    rcases hE z hz x hx hzx with ⟨rfl, hN⟩ | ⟨-, hN⟩
    · obtain ⟨d, hd, hdx⟩ := hN
      exact absurd ⟨hd, x, hdx, hzx⟩ (hno d)
    · exact hN
  have hγne : ∃ w, γ w := by
    by_contra hno
    push Not at hno
    apply hloc v₁
    intro z hz x hx hzx
    rcases hE z hz x hx hzx with ⟨-, hN⟩ | ⟨rfl, hN⟩
    · exact hN
    · obtain ⟨d, hd, hdx⟩ := hN
      exact absurd ⟨hd, x, hdx, hzx⟩ (hno d)
  have hnl' : ∀ w, (∀ u, α u → u = w) → (∀ u, γ u → u = w) → (R v₁ w).length = 1 →
      (R v₂ w).length = 1 → False := by
    intro w hαw hγw hs1 hs2
    apply hloc w
    intro z hz x hx hzx
    rcases hE z hz x hx hzx with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
    · obtain ⟨d, hd, hdx⟩ := hN
      have := hαw d ⟨hd, x, hdx, hzx⟩; subst this
      exact lastN hR hd (last_of_len_one hs1 hdx)
    · obtain ⟨d, hd, hdx⟩ := hN
      have := hγw d ⟨hd, x, hdx, hzx⟩; subst this
      exact lastN hR hd (last_of_len_one hs2 hdx)
  have hO1 : ¬ Out J v₁ v₂ α γ (fun w => (R v₁ w).length = 1) :=
    no_out hG hR hJ hne hna P hP hP2 hh hl hPd hE
  have hO2 : ¬ Out J v₂ v₁ γ α (fun w => (R v₂ w).length = 1) := by
    refine no_out hG hR hJ hne.symm (fun h => hna h.symm) P.reverse (ip_reverse hP)
      (by simpa using hP2) (by rw [List.head?_reverse]; exact hl)
      (by rw [List.getLast?_reverse]; exact hh) (fun z hz => hPd z (List.mem_reverse.mp hz)) ?_
    intro z hz x hx hzx
    rcases hE z (List.mem_reverse.mp hz) x hx hzx with h | h
    · exact Or.inr h
    · exact Or.inl h
  exfalso
  by_cases hb1 : ∃ wb, J.Adj v₁ wb ∧ ¬ α wb
  · rcases core hJ hne hna (α := α) (γ := γ) (s1 := fun w => (R v₁ w).length = 1)
      (s2 := fun w => (R v₂ w).length = 1) (fun w h => h.1) (fun w h => h.1) hαne hγne hnl' hb1
      with h | h
    · exact hO1 h
    · exact hO2 h
  · have hb2 : ∃ wb, J.Adj v₂ wb ∧ ¬ γ wb := by
      by_contra h2
      push Not at hb1 h2
      exact hall ⟨hb1, h2⟩
    rcases core hJ hne.symm (fun h => hna h.symm) (α := γ) (γ := α)
      (s1 := fun w => (R v₂ w).length = 1) (s2 := fun w => (R v₁ w).length = 1)
      (fun w h => h.1) (fun w h => h.1) hγne hαne
      (fun w h1 h2 h3 h4 => hnl' w h2 h1 h4 h3) hb2 with h | h
    · exact hO2 h
    · exact hO1 h
end SPGT.S58J
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (v₁ v₂ : W) (hne : v₁ ≠ v₂) (hna : ¬ J.Adj v₁ v₂) (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appN J R v₁)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appN J R v₂) :
    Outcome58 J G R P :=
  SPGT.S58J.claim3_main G hG J hJ R hR P hP hP2 hPd hnl v₁ v₂ hne hna h₁ h₂
