-- Prove2me | solution 1 for SPGT.S58.crst_5_8_claim7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:36:56.215986+00:00
-- url     : https://prove2.me/submissions/105d5a42-49ae-4d15-906b-091750434910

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
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Theorems.hex_b0.hex_1c.Thm_SPGT_S58_crst_5_8_claim6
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
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section c6a
theorem link3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (v : V) {A B C : List V} {a b c : V}
    (hA : IsInducedPath G A) (hB : IsInducedPath G B) (hC : IsInducedPath G C)
    (ha : A.head? = some a) (hb : B.head? = some b) (hc : C.head? = some c)
    (dAB : ∀ x ∈ A, x ∉ B) (dAC : ∀ x ∈ A, x ∉ C) (dBC : ∀ x ∈ B, x ∉ C)
    (eAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y ↔ x = a ∧ y = b)
    (eAC : ∀ x ∈ A, ∀ y ∈ C, G.Adj x y ↔ x = a ∧ y = c)
    (eBC : ∀ x ∈ B, ∀ y ∈ C, G.Adj x y ↔ x = b ∧ y = c)
    (vA : ∃ x ∈ A, G.Adj v x) (vB : ∃ x ∈ B, G.Adj v x) (vC : ∃ x ∈ C, G.Adj v x) :
    (G.Adj v a ∧ G.Adj v b) ∨ (G.Adj v a ∧ G.Adj v c) ∨ (G.Adj v b ∧ G.Adj v c) := by
  have sw : ∀ (X Y : List V) (x0 y0 : V), (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y ↔ x = x0 ∧ y = y0) →
      ∀ y ∈ Y, ∀ x ∈ X, G.Adj y x ↔ y = y0 ∧ x = x0 := by
    intro X Y x0 y0 h y hy x hx
    rw [G.adj_comm, h x hx y hy]; tauto
  obtain ⟨i, j, hij, h1, h2⟩ := SPGT.Tools.lemma_2_4 G hG v ![a, b, c] ![A, B, C]
    (by intro i; fin_cases i <;> simpa)
    (by intro i; fin_cases i <;> simpa)
    (by
      intro i j hij x hx
      fin_cases i <;> fin_cases j <;> simp at hij hx ⊢
      · exact dAB x hx
      · exact dAC x hx
      · exact fun h => dAB x h hx
      · exact dBC x hx
      · exact fun h => dAC x h hx
      · exact fun h => dBC x h hx)
    (by
      intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
      · exact eAB x hx y hy
      · exact eAC x hx y hy
      · exact sw A B a b eAB x hx y hy
      · exact eBC x hx y hy
      · exact sw A C a c eAC x hx y hy
      · exact sw B C b c eBC x hx y hy)
    (by intro i; fin_cases i <;> simpa)
  fin_cases i <;> fin_cases j <;> simp at hij h1 h2 <;> tauto
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem Trk.append_single {T : List W} {b : W} (hT : Trk J T) (hb : b ∉ T)
    (hadj : ∀ a, T.getLast? = some a → J.Adj a b) : Trk J (T ++ [b]) := by
  refine ⟨List.nodup_append.mpr ⟨hT.1, by simp, by simp; intro x hx h; subst h; exact hb hx⟩, ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h : i + 1 < T.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h]
    exact hT.2 i h
  · have hi' : i + 1 = T.length := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp only [List.getElem_singleton]
    apply hadj
    rw [List.getLast?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 2; omega
theorem Trk.reverse {T : List W} (hT : Trk J T) : Trk J T.reverse := by
  refine ⟨List.nodup_reverse.mpr hT.1, ?_⟩
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have := hT.2 (T.length - 1 - (i + 1)) (by omega)
  have e : T.length - 1 - (i + 1) + 1 = T.length - 1 - i := by omega
  simp only [e] at this
  exact this.symm
theorem Trk.take {T : List W} (hT : Trk J T) (n : ℕ) : Trk J (T.take n) := by
  refine ⟨hT.1.sublist (List.take_sublist _ _), ?_⟩
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact hT.2 i (by omega)
theorem Trk.drop {T : List W} (hT : Trk J T) (n : ℕ) : Trk J (T.drop n) := by
  refine ⟨hT.1.sublist (List.drop_sublist _ _), ?_⟩
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have := hT.2 (n + i) (by omega)
  simpa [Nat.add_assoc] using this
theorem chain_append_single : ∀ (T : List W) (a b : W), T.getLast? = some a →
    chain R (T ++ [b]) = chain R T ++ R a b
  | [], _, _, h => by simp at h
  | [x], a, b, h => by simp at h; subst h; simp [chain]
  | x :: y :: t, a, b, h => by
    have h' : (y :: t).getLast? = some a := by rw [List.getLast?_cons_cons] at h; exact h
    show chain R (x :: y :: (t ++ [b])) = _
    rw [chain_cons2, chain_cons2]
    have := chain_append_single (y :: t) a b h'
    simp only [List.cons_append] at this
    rw [this, List.append_assoc]
theorem head_cons {l : List W} {w : W} (h : l.head? = some w) : ∃ t, l = w :: t := by
  rcases l with _ | ⟨x, t⟩
  · simp at h
  · simp at h; subst h; exact ⟨t, rfl⟩
theorem chain_noedge (hR : IsAppearance J G R) {T : List W} (hT : Trk J T) {a b : W}
    (hab : J.Adj a b) (h : a ∉ T ∨ b ∉ T) : ∀ x ∈ chain R T, x ∉ R a b := by
  intro x hx hx'
  obtain ⟨c, d, hc, hd, hcd, hxc⟩ := chain_mem hR T hT x hx
  rcases sym2_cases (same_edge hR hcd hab hxc hx') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · tauto
  · tauto
theorem cross (hR : IsAppearance J G R) {T : List W} (hT : Trk J T) {a b : W} (hab : J.Adj a b)
    {x y : V} (hx : x ∈ chain R T) (hxR : x ∉ R a b) (hy : y ∈ R a b) (hxy : G.Adj x y) :
    ∃ t, (t = a ∨ t = b) ∧ t ∈ T ∧ x ∈ appN J R t ∧ y ∈ appN J R t := by
  obtain ⟨c, d, hc, hd, hcd, hxc⟩ := chain_mem hR T hT x hx
  have hne : s(c, d) ≠ s(a, b) := by
    intro he
    rcases sym2_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxR hxc
    · exact hxR ((mem_rev hR hcd).mpr hxc)
  obtain ⟨t, ht1, ht2, hxN, hyN⟩ := adj_cross hR hcd hab hne hxc hy hxy
  refine ⟨t, ht2, ?_, hxN, hyN⟩
  rcases ht1 with rfl | rfl
  · exact hc
  · exact hd
theorem chain_eq_nil {T : List W} {w : W} (hT : Trk J T) (h0 : T.head? = some w)
    (h1 : T.getLast? = some w) : chain R T = [] := by
  rcases T with _ | ⟨x, t⟩
  · simp at h0
  rcases t with _ | ⟨y, t⟩
  · rfl
  · exfalso
    simp at h0; subst h0
    rw [List.getLast?_cons_cons] at h1
    exact hT.notmem (mem_of_last h1)
theorem chains_w (hR : IsAppearance J G R) {S T : List W} {w : W} (hS : Trk J S) (hT : Trk J T)
    (hS0 : S.head? = some w) (hT0 : T.head? = some w) (hST : ∀ x ∈ S, x ∈ T → x = w) :
    (∀ x ∈ chain R S, x ∉ chain R T) ∧
    (∀ x ∈ chain R S, ∀ y ∈ chain R T, G.Adj x y ↔
      (chain R S).head? = some x ∧ (chain R T).head? = some y) := by
  have key : ∀ x ∈ chain R S, ∀ y ∈ chain R T, x = y ∨ G.Adj x y →
      (chain R S).head? = some x ∧ (chain R T).head? = some y ∧ x ≠ y := by
    intro x hx y hy hxy
    obtain ⟨c, d, hc, hd, hcd, hxc⟩ := chain_mem hR S hS x hx
    obtain ⟨c', d', hc', hd', hcd', hyc⟩ := chain_mem hR T hT y hy
    have hne : s(c, d) ≠ s(c', d') := by
      intro he
      rcases sym2_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcd.ne ((hST c hc hc').trans (hST d hd hd').symm)
      · exact hcd.ne ((hST c hc hd').trans (hST d hd hc').symm)
    rcases hxy with rfl | hxy
    · exact absurd (same_edge hR hcd hcd' hxc hyc) hne
    obtain ⟨t, ht1, ht2, hxN, hyN⟩ := adj_cross hR hcd hcd' hne hxc hyc hxy
    have htS : t ∈ S := by rcases ht1 with rfl | rfl <;> assumption
    have htT : t ∈ T := by rcases ht2 with rfl | rfl <;> assumption
    have htw := hST t htS htT
    rw [htw] at hxN hyN
    obtain ⟨S', rfl⟩ := head_cons hS0
    obtain ⟨T', rfl⟩ := head_cons hT0
    refine ⟨chain_N_head hR w S' hS x hx hxN, chain_N_head hR w T' hT y hy hyN, ?_⟩
    rintro rfl; exact absurd (same_edge hR hcd hcd' hxc hyc) hne
  refine ⟨fun x hx hx' => (key x hx x hx' (Or.inl rfl)).2.2 rfl, ?_⟩
  intro x hx y hy
  constructor
  · intro h; have := key x hx y hy (Or.inr h); exact ⟨this.1, this.2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨S', rfl⟩ := head_cons hS0
    obtain ⟨T', rfl⟩ := head_cons hT0
    rcases S' with _ | ⟨s1, S'⟩
    · simp [chain] at hx
    rcases T' with _ | ⟨t1, T'⟩
    · simp [chain] at hy
    have hxN := chain_head_N hR w s1 S' hS x h1
    have hyN := chain_head_N hR w t1 T' hT y h2
    apply adjN hR hxN hyN
    rintro rfl
    obtain ⟨c, d, hc, hd, hcd, hxc⟩ := chain_mem hR _ hS x hx
    obtain ⟨c', d', hc', hd', hcd', hyc⟩ := chain_mem hR _ hT x hy
    rcases sym2_cases (same_edge hR hcd hcd' hxc hyc) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcd.ne ((hST c hc hc').trans (hST d hd hd').symm)
    · exact hcd.ne ((hST c hc hd').trans (hST d hd hc').symm)
theorem notmem_drop_head {l : List V} {y : V} (hnd : l.Nodup) (hy : l.head? = some y) {j : ℕ}
    (hj : 0 < j) : y ∉ l.drop j := by
  rcases l with _ | ⟨x, t⟩
  · simp at hy
  simp at hy; subst hy
  rcases j with _ | j
  · omega
  simp only [List.drop_succ_cons]
  exact fun h => (List.nodup_cons.mp hnd).1 (List.mem_of_mem_drop h)
theorem notmem_take_last {l : List V} {y : V} (hnd : l.Nodup) (hy : l.getLast? = some y) {j : ℕ}
    (hj : j < l.length) : y ∉ l.take j := by
  intro h
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem h
  simp only [List.length_take] at hi
  rw [List.getElem_take] at hiy
  rw [← hiy, last_iff hnd (by omega)] at hy
  omega
theorem take_drop_disj {l : List V} (hnd : l.Nodup) {i j : ℕ} (hij : i ≤ j) :
    ∀ x ∈ l.take i, x ∉ l.drop j := by
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨b, hb, hb'⟩ := List.getElem_of_mem hx'
  simp only [List.length_take, List.length_drop] at ha hb
  rw [List.getElem_take] at hb'
  rw [List.getElem_drop] at hb'
  have := (hnd.getElem_inj_iff).mp hb'
  omega
theorem trunc {T : List W} (hT : Trk J T) (S : Set W) (hS : ∃ x ∈ T, x ∈ S) :
    ∃ T', Trk J T' ∧ T'.head? = T.head? ∧ (∀ x ∈ T', x ∈ T) ∧
      ∃ z, T'.getLast? = some z ∧ z ∈ S ∧ ∀ x ∈ T', x ∈ S → x = z := by
  classical
  have hex : ∃ f, f < T.length ∧ T[f]? ∈ (Option.some '' S) := by
    obtain ⟨x, hx, hxS⟩ := hS
    obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hx
    exact ⟨f, hf, by rw [List.getElem?_eq_getElem hf]; exact ⟨_, hxS, rfl⟩⟩
  let f := Nat.find hex
  have hf : f < T.length := (Nat.find_spec hex).1
  have hfS : T[f] ∈ S := by
    have := (Nat.find_spec hex).2
    rw [List.getElem?_eq_getElem hf] at this
    obtain ⟨y, hy, hy'⟩ := this
    exact Option.some_inj.mp hy' ▸ hy
  have hmin : ∀ g (hg : g < f), T[g]'(by omega) ∉ S := by
    intro g hg hgS
    exact Nat.find_min hex hg ⟨by omega, by rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, hgS, rfl⟩⟩
  refine ⟨T.take (f + 1), hT.take _, ?_, fun x hx => List.mem_of_mem_take hx, T[f], ?_, hfS, ?_⟩
  · rcases T with _ | ⟨a, t⟩
    · simp at hf
    · simp
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_take]
    rw [List.getElem?_take]
    have e : min (f + 1) T.length - 1 = f := by omega
    rw [e, if_pos (by omega), List.getElem?_eq_getElem hf]
  · intro x hx hxS
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hg
    rw [List.getElem_take]
    by_contra hne
    have hgf : g ≠ f := by rintro rfl; exact hne rfl
    exact hmin g (by omega) (by rw [List.getElem_take] at hxS; exact hxS)
end c6a
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section c6b
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem ip_adj_idx {l : List V} (hl : IsInducedPath G l) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) : G.Adj l[a] l[b] ↔ (a + 1 = b ∨ b + 1 = a) :=
  hl.2.2 ⟨a, ha⟩ ⟨b, hb⟩
theorem chain_head_mem (hR : IsAppearance J G R) {T : List W} {w : W} (hT : Trk J T)
    (h0 : T.head? = some w) {h : V} (hh : (chain R T).head? = some h) : h ∈ appN J R w := by
  obtain ⟨T', rfl⟩ := head_cons h0
  rcases T' with _ | ⟨b, t⟩
  · simp [chain] at hh
  · exact chain_head_N hR w b t hT h hh
theorem chain_N_head' (hR : IsAppearance J G R) {T : List W} {w : W} (hT : Trk J T)
    (h0 : T.head? = some w) {x : V} (hx : x ∈ chain R T) (hxN : x ∈ appN J R w) :
    (chain R T).head? = some x := by
  obtain ⟨T', rfl⟩ := head_cons h0
  exact chain_N_head hR w T' hT x hx hxN
theorem head_append_ne {l m : List V} {x : V} (hx : x ∈ l) : (l ++ m).head? = l.head? := by
  rcases l with _ | ⟨a, l⟩
  · simp at hx
  · simp
theorem frame_link [Fintype V] [DecidableEq V] (hG : IsBerge G) (hR : IsAppearance J G R)
    {u v1 v2 w : W} (h12 : J.Adj v1 v2) (hu1 : u ≠ v1) (hu2 : u ≠ v2) (hwu : w ≠ u)
    {T1 T2 T3 : List W} (hT1 : Trk J T1) (hT2 : Trk J T2) (hT3 : Trk J T3)
    (h1w : T1.head? = some w) (h2w : T2.head? = some w) (h3w : T3.head? = some w)
    (h1e : T1.getLast? = some v1) (h2e : T2.getLast? = some v2) (h3e : T3.getLast? = some u)
    (h12' : ∀ x ∈ T1, x ∈ T2 → x = w) (h13' : ∀ x ∈ T1, x ∈ T3 → x = w)
    (h23' : ∀ x ∈ T2, x ∈ T3 → x = w) (hv2T1 : v2 ∉ T1)
    (hc2 : ∀ x ∈ chain R T2, x ∉ R v1 v2)
    {i' j' : ℕ} (hi' : 1 ≤ i') (hij : i' + 1 ≤ j') (hj' : j' + 1 ≤ (R v1 v2).length)
    {Q : List V} {p1 : V} (hQ : IsInducedPath G Q) (hQh : Q.head? = some p1)
    (hQd : ∀ q ∈ Q, q ∉ appVerts J R)
    (hQa : ∀ q ∈ Q, ∀ x ∈ appVerts J R, G.Adj q x → (q = p1 ∧ x ∈ appN J R u) ∨
      (x ∈ R v1 v2 ∧ x ∉ (R v1 v2).take i' ∧ x ∉ (R v1 v2).drop j'))
    (hp1c : ∀ c3, (chain R T3).getLast? = some c3 → G.Adj p1 c3)
    {v : V} (hv : ∀ x ∈ appVerts J R, G.Adj v x → x ∈ R v1 v2)
    (hv1 : ∃ x ∈ chain R T1 ++ (R v1 v2).take i', G.Adj v x)
    (hv2 : ∃ x ∈ chain R T2 ++ ((R v1 v2).drop j').reverse, G.Adj v x)
    (hv3 : ∃ x ∈ chain R T3 ++ Q, G.Adj v x) : False := by
  classical
  set R0 := R v1 v2 with hR0
  have ip0 : IsInducedPath G R0 := rung_ip hR h12
  have nd0 : R0.Nodup := ip0.2.1
  have hlen0 : 0 < R0.length := List.length_pos_iff.mpr ip0.1
  obtain ⟨y0, hy0⟩ : ∃ y0, R0.head? = some y0 := ⟨_, List.head?_eq_some_head ip0.1⟩
  obtain ⟨ym, hym⟩ : ∃ ym, R0.getLast? = some ym := ⟨_, List.getLast?_eq_some_getLast ip0.1⟩
  have hy0N : y0 ∈ appN J R v1 := headN hR h12 hy0
  have hymN : ym ∈ appN J R v2 := lastN hR h12 hym
  have N1R : ∀ x ∈ R0, x ∈ appN J R v1 → x = y0 := fun x hx hxN =>
    (Option.some_inj.mp (((memN hR h12 hx).mp hxN).symm.trans hy0))
  have N2R : ∀ x ∈ R0, x ∈ appN J R v2 → x = ym := fun x hx hxN =>
    (Option.some_inj.mp (((memN' hR h12 hx).mp hxN).symm.trans hym))
  have NuR : ∀ x ∈ R0, x ∉ appN J R u := by
    intro x hx hxN
    rcases appN_end hR h12 hx hxN with h | h
    · exact hu1 h
    · exact hu2 h
  have y0L2 : y0 ∉ R0.drop j' := notmem_drop_head nd0 hy0 (by omega)
  have ymL1 : ym ∉ R0.take i' := notmem_take_last nd0 hym (by omega)
  have hv1T1 : v1 ∈ T1 := mem_of_last h1e
  have hwT1 : w ∈ T1 := mem_of_head h1w
  have hwv2 : w ≠ v2 := fun h => hv2T1 (h ▸ hwT1)
  have hv2T3 : v2 ∉ T3 := fun h => hv2T1 (h23' v2 (mem_of_last h2e) h ▸ hwT1)
  have hc1 : ∀ x ∈ chain R T1, x ∉ R0 := chain_noedge hR hT1 h12 (Or.inr hv2T1)
  have hc3 : ∀ x ∈ chain R T3, x ∉ R0 := chain_noedge hR hT3 h12 (Or.inr hv2T3)
  have hT2l : 2 ≤ T2.length := two_le_of_ne h2w h2e hwv2
  have hT3l : 2 ≤ T3.length := two_le_of_ne h3w h3e hwu
  have hL2m : ∀ x ∈ (R0.drop j').reverse, x ∈ R0 := fun x hx =>
    List.mem_of_mem_drop (List.mem_reverse.mp hx)
  have hL1m : ∀ x ∈ R0.take i', x ∈ R0 := fun x hx => List.mem_of_mem_take hx
  have hA0 : ∀ x ∈ R0, x ∈ appVerts J R := fun x hx => appVerts_of hR h12 hx
  have hT1e : Trk J (T1 ++ [v2]) := Trk.append_single hT1 hv2T1 (by
    intro a ha; rw [h1e] at ha; rw [← Option.some_inj.mp ha]; exact h12)
  have hT1e0 : (T1 ++ [v2]).head? = some w := by rw [head_append_ne hwT1]; exact h1w
  have hE1 : chain R (T1 ++ [v2]) = chain R T1 ++ R0 := chain_append_single T1 v1 v2 h1e
  have hP1eq : chain R T1 ++ R0.take i' =
      (chain R (T1 ++ [v2])).take ((chain R T1).length + i') := by
    rw [hE1, List.take_append]; simp
  have hE1ip : IsInducedPath G (chain R (T1 ++ [v2])) :=
    chain_ip hR _ hT1e (by simp; exact List.length_pos_iff.mpr (List.ne_nil_of_mem hwT1))
  have ip1 : IsInducedPath G (chain R T1 ++ R0.take i') := by
    rw [hP1eq]; exact ip_take hE1ip (by omega)
  obtain ⟨h1, hh1⟩ : ∃ h1, (chain R T1 ++ R0.take i').head? = some h1 :=
    ⟨_, List.head?_eq_some_head ip1.1⟩
  have hh1E : (chain R (T1 ++ [v2])).head? = some h1 := by
    rw [hP1eq, List.head?_take, if_neg (by omega)] at hh1; exact hh1
  have h1N : h1 ∈ appN J R w := chain_head_mem hR hT1e hT1e0 hh1E
  have P1N : ∀ x ∈ chain R T1 ++ R0.take i', x ∈ appN J R w → x = h1 := by
    intro x hx hxN
    have hxE : x ∈ chain R (T1 ++ [v2]) := by
      rw [hE1]; rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hL1m x h)
    exact Option.some_inj.mp ((chain_N_head' hR hT1e hT1e0 hxE hxN).symm.trans hh1E)
  have ipC2 : IsInducedPath G (chain R T2) := chain_ip hR _ hT2 hT2l
  have ipL2 : IsInducedPath G (R0.drop j').reverse := ip_reverse (ip_drop ip0 (by omega))
  have hL2h : (R0.drop j').reverse.head? = some ym := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega)]; exact hym
  have ip2 : IsInducedPath G (chain R T2 ++ (R0.drop j').reverse) := by
    apply ip_append ipC2 ipL2 (fun x hx hx' => hc2 x hx (hL2m x hx'))
    intro x hx y hy
    rw [hL2h]
    constructor
    · intro hxy
      obtain ⟨t, ht, htT, hxN, hyN⟩ := cross hR hT2 h12 hx (hc2 x hx) (hL2m y hy) hxy
      rcases ht with rfl | rfl
      · exact absurd (N1R y (hL2m y hy) hyN ▸ List.mem_reverse.mp hy) y0L2
      · exact ⟨chain_N_last hR T2 hT2 t h2e x hx hxN, by rw [N2R y (hL2m y hy) hyN]⟩
    · rintro ⟨h1', h2'⟩
      cases Option.some_inj.mp h2'
      exact adjN hR (chain_last_N hR T2 hT2 v2 h2e x h1') hymN
        (fun h => hc2 x hx (h ▸ mem_of_last hym))
  obtain ⟨h2, hh2⟩ : ∃ h2, (chain R T2).head? = some h2 := ⟨_, List.head?_eq_some_head ipC2.1⟩
  have hh2P : (chain R T2 ++ (R0.drop j').reverse).head? = some h2 := by
    rw [head_append_ne (mem_of_head hh2)]; exact hh2
  have h2N : h2 ∈ appN J R w := chain_head_mem hR hT2 h2w hh2
  have h2R : h2 ∉ R0 := hc2 h2 (mem_of_head hh2)
  have h2A : h2 ∈ appVerts J R := cf_app hR hT2 h2 (mem_of_head hh2)
  have ipC3 : IsInducedPath G (chain R T3) := chain_ip hR _ hT3 hT3l
  have ip3 : IsInducedPath G (chain R T3 ++ Q) := by
    apply ip_append ipC3 hQ (fun x hx hx' => hQd x hx' (cf_app hR hT3 x hx))
    intro x hx q hq
    constructor
    · intro hxq
      rcases hQa q hq x (cf_app hR hT3 x hx) hxq.symm with ⟨rfl, hxN⟩ | ⟨hxR, -⟩
      · exact ⟨chain_N_last hR T3 hT3 u h3e x hx hxN, hQh⟩
      · exact absurd hxR (hc3 x hx)
    · rintro ⟨h1', h2'⟩
      rw [hQh] at h2'; cases Option.some_inj.mp h2'
      exact (hp1c x h1').symm
  obtain ⟨h3, hh3⟩ : ∃ h3, (chain R T3).head? = some h3 := ⟨_, List.head?_eq_some_head ipC3.1⟩
  have hh3P : (chain R T3 ++ Q).head? = some h3 := by
    rw [head_append_ne (mem_of_head hh3)]; exact hh3
  have h3N : h3 ∈ appN J R w := chain_head_mem hR hT3 h3w hh3
  have h3R : h3 ∉ R0 := hc3 h3 (mem_of_head hh3)
  have h3A : h3 ∈ appVerts J R := cf_app hR hT3 h3 (mem_of_head hh3)
  have c12 := chains_w hR hT1 hT2 h1w h2w h12'
  have c13 := chains_w hR hT1 hT3 h1w h3w h13'
  have c23 := chains_w hR hT2 hT3 h2w h3w h23'
  have hQA : ∀ q ∈ Q, ∀ x, x ∈ appVerts J R → q ≠ x := fun q hq x hx h => hQd q hq (h ▸ hx)
  have uT1 : ∀ x ∈ chain R T1, x ∉ appN J R u := by
    intro x hx hxN
    obtain ⟨c, d, hc, hd, hcd, hxc⟩ := chain_mem hR T1 hT1 x hx
    rcases appN_end hR hcd hxc hxN with rfl | rfl
    · exact hwu (h13' _ hc (mem_of_last h3e)).symm
    · exact hwu (h13' _ hd (mem_of_last h3e)).symm
  have uT2 : ∀ x ∈ chain R T2, x ∉ appN J R u := by
    intro x hx hxN
    obtain ⟨c, d, hc, hd, hcd, hxc⟩ := chain_mem hR T2 hT2 x hx
    rcases appN_end hR hcd hxc hxN with rfl | rfl
    · exact hwu (h23' _ hc (mem_of_last h3e)).symm
    · exact hwu (h23' _ hd (mem_of_last h3e)).symm
  have v1w2 : v1 ∈ T2 → v1 = w := h12' v1 hv1T1
  have v1w3 : v1 ∈ T3 → v1 = w := h13' v1 hv1T1
  have key := link3 hG v ip1 ip2 ip3 hh1 hh2P hh3P
    (by 
      intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact c12.1 x hx hx'
      · exact hc1 x hx (hL2m x hx')
      · exact hc2 x hx' (hL1m x hx)
      · exact take_drop_disj nd0 (by omega) x hx (List.mem_reverse.mp hx'))
    (by 
      intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact c13.1 x hx hx'
      · exact hQd x hx' (cf_app hR hT1 x hx)
      · exact hc3 x hx' (hL1m x hx)
      · exact hQd x hx' (hA0 x (hL1m x hx)))
    (by 
      intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact c23.1 x hx hx'
      · exact hQd x hx' (cf_app hR hT2 x hx)
      · exact hc3 x hx' (hL2m x hx)
      · exact hQd x hx' (hA0 x (hL2m x hx)))
    (by 
      intro x hx y hy
      constructor
      · intro hxy
        rcases List.mem_append.mp hx with hx' | hx' <;> rcases List.mem_append.mp hy with hy' | hy'
        · have := (c12.2 x hx' y hy').mp hxy
          refine ⟨P1N x hx (chain_head_mem hR hT1 h1w this.1), Option.some_inj.mp (this.2.symm.trans hh2)⟩
        · exfalso
          obtain ⟨t, ht, htT, hxN, hyN⟩ := cross hR hT1 h12 hx' (hc1 x hx') (hL2m y hy') hxy
          rcases ht with rfl | rfl
          · exact y0L2 (N1R y (hL2m y hy') hyN ▸ List.mem_reverse.mp hy')
          · exact hv2T1 htT
        · obtain ⟨t, ht, htT, hyN, hxN⟩ := cross hR hT2 h12 hy' (hc2 y hy') (hL1m x hx') hxy.symm
          rcases ht with rfl | rfl
          · have := v1w2 htT; subst this
            exact ⟨P1N x hx hxN, Option.some_inj.mp ((chain_N_head' hR hT2 h2w hy' hyN).symm.trans hh2)⟩
          · exact absurd (N2R x (hL1m x hx') hxN ▸ hx') ymL1
        · exfalso
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx'
          obtain ⟨b, hb, hb'⟩ := List.getElem_of_mem (List.mem_reverse.mp hy')
          simp only [List.length_take, List.length_drop] at ha hb
          rw [List.getElem_take] at hxy
          rw [List.getElem_drop] at hb'
          rw [← hb', ip_adj_idx ip0] at hxy
          omega
      · rintro ⟨rfl, rfl⟩
        exact adjN hR h1N h2N (fun h => h2R (by
          subst h
          rcases List.mem_append.mp (mem_of_head hh1) with h' | h'
          · exact absurd (mem_of_head hh2) (c12.1 _ h')
          · exact hL1m _ h')))
    (by 
      intro x hx y hy
      constructor
      · intro hxy
        rcases List.mem_append.mp hx with hx' | hx' <;> rcases List.mem_append.mp hy with hy' | hy'
        · have := (c13.2 x hx' y hy').mp hxy
          refine ⟨P1N x hx (chain_head_mem hR hT1 h1w this.1), Option.some_inj.mp (this.2.symm.trans hh3)⟩
        · exfalso
          rcases hQa y hy' x (cf_app hR hT1 x hx') hxy.symm with ⟨-, hxN⟩ | ⟨hxR, -⟩
          · exact uT1 x hx' hxN
          · exact hc1 x hx' hxR
        · obtain ⟨t, ht, htT, hyN, hxN⟩ := cross hR hT3 h12 hy' (hc3 y hy') (hL1m x hx') hxy.symm
          rcases ht with rfl | rfl
          · have := v1w3 htT; subst this
            exact ⟨P1N x hx hxN, Option.some_inj.mp ((chain_N_head' hR hT3 h3w hy' hyN).symm.trans hh3)⟩
          · exact absurd htT hv2T3
        · exfalso
          rcases hQa y hy' x (hA0 x (hL1m x hx')) hxy.symm with ⟨-, hxN⟩ | ⟨-, hxt, -⟩
          · exact NuR x (hL1m x hx') hxN
          · exact hxt hx'
      · rintro ⟨rfl, rfl⟩
        exact adjN hR h1N h3N (fun h => h3R (by
          subst h
          rcases List.mem_append.mp (mem_of_head hh1) with h' | h'
          · exact absurd (mem_of_head hh3) (c13.1 _ h')
          · exact hL1m _ h')))
    (by 
      intro x hx y hy
      constructor
      · intro hxy
        rcases List.mem_append.mp hx with hx' | hx' <;> rcases List.mem_append.mp hy with hy' | hy'
        · have := (c23.2 x hx' y hy').mp hxy
          exact ⟨Option.some_inj.mp (this.1.symm.trans hh2), Option.some_inj.mp (this.2.symm.trans hh3)⟩
        · exfalso
          rcases hQa y hy' x (cf_app hR hT2 x hx') hxy.symm with ⟨-, hxN⟩ | ⟨hxR, -⟩
          · exact uT2 x hx' hxN
          · exact hc2 x hx' hxR
        · exfalso
          obtain ⟨t, ht, htT, hyN, hxN⟩ := cross hR hT3 h12 hy' (hc3 y hy') (hL2m x hx') hxy.symm
          rcases ht with rfl | rfl
          · exact y0L2 (N1R x (hL2m x hx') hxN ▸ List.mem_reverse.mp hx')
          · exact hv2T3 htT
        · exfalso
          rcases hQa y hy' x (hA0 x (hL2m x hx')) hxy.symm with ⟨-, hxN⟩ | ⟨-, -, hxd⟩
          · exact NuR x (hL2m x hx') hxN
          · exact hxd (List.mem_reverse.mp hx')
      · rintro ⟨rfl, rfl⟩
        exact adjN hR h2N h3N (fun h => c23.1 _ (mem_of_head hh2) (h ▸ mem_of_head hh3)))
    hv1 hv2 hv3
  have nh2 : ¬ G.Adj v h2 := fun h => h2R (hv h2 h2A h)
  have nh3 : ¬ G.Adj v h3 := fun h => h3R (hv h3 h3A h)
  tauto
end c6b
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section c6c
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem exists_out3 [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (a b c : W) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  have h4 := hJ.1
  have : ({a, b, c} : Finset W).card < (Finset.univ : Finset W).card := by
    rw [Finset.card_univ]
    calc ({a, b, c} : Finset W).card ≤ 3 := Finset.card_le_three
      _ < Fintype.card W := by omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.1, hz.2.1, hz.2.2⟩
theorem nbr_avoid [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (v a b : W) (ha : v ≠ a)
    (hb : v ≠ b) : ∃ y, J.Adj v y ∧ y ≠ a ∧ y ≠ b := by
  obtain ⟨z, hza, hzb, hzv⟩ := exists_out3 hJ a b v
  obtain ⟨T, hT, h0, h1, hS⟩ := jpath hJ {a, b} (Finset.card_le_two) (a := v) (b := z)
    (by simp [ha, hb]) (by simp [hza, hzb])
  obtain ⟨T', rfl⟩ := head_cons h0
  rcases T' with _ | ⟨y, t⟩
  · simp at h1; exact absurd h1.symm hzv
  have hy := hS y (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact ⟨y, hT.adj01, hy.1, hy.2⟩
theorem frame_exists [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {u v1 v2 t' : W} (h12 : J.Adj v1 v2) (hu1 : u ≠ v1) (hu2 : u ≠ v2) (hut : J.Adj u t')
    (ht2 : t' ≠ v2) :
    ∃ w T1 T2 T3, Trk J T1 ∧ Trk J T2 ∧ Trk J T3 ∧ T1.head? = some w ∧ T2.head? = some w ∧
      T3.head? = some w ∧ T1.getLast? = some v1 ∧ T2.getLast? = some v2 ∧
      T3.getLast? = some u ∧ (∀ x ∈ T1, x ∈ T2 → x = w) ∧ (∀ x ∈ T1, x ∈ T3 → x = w) ∧
      (∀ x ∈ T2, x ∈ T3 → x = w) ∧ v2 ∉ T1 ∧ w ≠ u ∧ (∀ x ∈ chain R T2, x ∉ R v1 v2) ∧
      (chain R T3).getLast? = (R u t').head? ∧ ∃ X, chain R T3 = X ++ R t' u := by
  classical
  have hv12 : v1 ≠ v2 := h12.ne
  obtain ⟨y, hv1y, hyu, hyv2⟩ := nbr_avoid hJ v1 u v2 hu1.symm hv12
  have hyv1 : y ≠ v1 := hv1y.ne.symm
  obtain ⟨π, hπ, hπ0, hπ1, hπS⟩ := jpath hJ {u, v1} (Finset.card_le_two) (a := y) (b := v2)
    (by simp [hyu, hyv1]) (by simp [hu2.symm, hv12.symm])
  have hπu : u ∉ π := fun h => hπS u h (by simp)
  have hπv1 : v1 ∉ π := fun h => hπS v1 h (by simp)
  set σ := v1 :: π with hσ
  have hσT : Trk J σ := Trk.cons hπ hπv1 (by intro b hb; rw [hπ0] at hb; cases hb; exact hv1y)
  have hσu : u ∉ σ := by simp [hσ, hu1, hπu]
  have hσ1 : σ.getLast? = some v2 := by
    rw [hσ, List.getLast?_cons, hπ1]; rfl
  have hv2σ : v2 ∈ σ := mem_of_last hσ1
  have ht'u : t' ≠ u := hut.ne.symm
  obtain ⟨τ0, hτ0, hτ00, hτ01, hτ0S⟩ := jpath hJ {u, v2} (Finset.card_le_two) (a := t') (b := v1)
    (by simp [ht'u, ht2]) (by simp [hu1.symm, hv12])
  obtain ⟨τ, hτ, hτh, hττ0, w, hτw, hwσ, hτσ⟩ :=
    trunc hτ0 {x | x ∈ σ} ⟨v1, mem_of_last hτ01, by simp [hσ]⟩
  rw [hτ00] at hτh
  have hτu : u ∉ τ := fun h => hτ0S u (hττ0 u h) (by simp)
  have hτv2 : v2 ∉ τ := fun h => hτ0S v2 (hττ0 v2 h) (by simp)
  have hwτ : w ∈ τ := mem_of_last hτw
  have hwu : w ≠ u := fun h => hτu (h ▸ hwτ)
  have hwv2 : w ≠ v2 := fun h => hτv2 (h ▸ hwτ)
  have huτ : Trk J (u :: τ) := Trk.cons hτ hτu (by intro b hb; rw [hτh] at hb; cases hb; exact hut)
  set T3 := (u :: τ).reverse with hT3
  have hT3T : Trk J T3 := huτ.reverse
  have hT3h : T3.head? = some w := by
    rw [hT3, List.head?_reverse, List.getLast?_cons, hτw]; rfl
  have hT3l : T3.getLast? = some u := by rw [hT3, List.getLast?_reverse]; rfl
  have hT3m : ∀ x ∈ T3, x = u ∨ x ∈ τ := by
    intro x hx; rw [hT3, List.mem_reverse, List.mem_cons] at hx; exact hx
  obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hwσ
  have hσnd : σ.Nodup := hσT.1
  have hσlen : σ.length = π.length + 1 := rfl
  have hlast : σ[σ.length - 1]'(by omega) = v2 := by
    have := hσ1; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some_inj.mp this
  have hil : i + 1 < σ.length := by
    by_contra h
    have : i = σ.length - 1 := by omega
    subst this; exact hwv2 (hiw.symm.trans hlast)
  set T1 := (σ.take (i + 1)).reverse with hT1
  set T2 := σ.drop i with hT2
  have hT1T : Trk J T1 := (hσT.take _).reverse
  have hT2T : Trk J T2 := hσT.drop _
  have hT1h : T1.head? = some w := by
    rw [hT1, List.head?_reverse, List.getLast?_eq_getElem?]
    simp only [List.length_take]
    rw [List.getElem?_take, if_pos (by omega)]
    have e : min (i + 1) σ.length - 1 = i := by omega
    rw [e, List.getElem?_eq_getElem hi, hiw]
  have hT1l : T1.getLast? = some v1 := by
    rw [hT1, List.getLast?_reverse, List.head?_take, if_neg (by omega)]; rfl
  have hT2h : T2.head? = some w := by
    rw [hT2, List.head?_drop, List.getElem?_eq_getElem hi, hiw]
  have hT2l : T2.getLast? = some v2 := by
    rw [hT2, List.getLast?_drop, if_neg (by omega)]; exact hσ1
  have hT1σ : ∀ x ∈ T1, x ∈ σ := fun x hx => List.mem_of_mem_take (List.mem_reverse.mp hx)
  have hT2σ : ∀ x ∈ T2, x ∈ σ := fun x hx => List.mem_of_mem_drop hx
  have h12' : ∀ x ∈ T1, x ∈ T2 → x = w := by
    intro x hx hx'
    rw [hT1, List.mem_reverse] at hx
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨b, hb, hb'⟩ := List.getElem_of_mem hx'
    simp only [List.length_take, List.length_drop] at ha hb
    rw [List.getElem_take] at hb' ⊢
    rw [List.getElem_drop] at hb'
    have := (hσnd.getElem_inj_iff).mp hb'
    rw [← hiw]; congr 1; omega
  have h3 : ∀ x ∈ σ, x ∈ T3 → x = w := by
    intro x hx hx3
    rcases hT3m x hx3 with rfl | hxτ
    · exact absurd hx hσu
    · exact hτσ x hxτ hx
  have hv2T1 : v2 ∉ T1 := by
    intro h
    rw [hT1, List.mem_reverse] at h
    obtain ⟨a, ha, ha'⟩ := List.getElem_of_mem h
    simp only [List.length_take] at ha
    rw [List.getElem_take, ← hlast] at ha'
    have := (hσnd.getElem_inj_iff).mp ha'
    omega
  refine ⟨w, T1, T2, T3, hT1T, hT2T, hT3T, hT1h, hT2h, hT3h, hT1l, hT2l, hT3l, h12',
    fun x hx => h3 x (hT1σ x hx), fun x hx => h3 x (hT2σ x hx), hv2T1, hwu, ?_, ?_⟩
  · 
    by_cases hi0 : i = 0
    · have hT2σ' : T2 = σ := by rw [hT2, hi0, List.drop_zero]
      rw [hT2σ']
      obtain ⟨π', rfl⟩ := head_cons hπ0
      rw [hσ, chain_cons2]
      intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx
      · rcases sym2_cases (same_edge hR hv1y h12 hx hx') with ⟨-, h⟩ | ⟨h, -⟩
        · exact hyv2 h
        · exact hv12 h
      · exact chain_noedge hR hπ h12 (Or.inl hπv1) x hx hx'
    · apply chain_noedge hR hT2T h12 (Or.inl ?_)
      intro h
      obtain ⟨b, hb, hb'⟩ := List.getElem_of_mem h
      rw [List.getElem_drop] at hb'
      have h0 : σ[0] = v1 := rfl
      rw [← h0] at hb'
      have := (hσnd.getElem_inj_iff).mp hb'
      omega
  · 
    have hτr : τ.reverse.getLast? = some t' := by rw [List.getLast?_reverse]; exact hτh
    have hT3eq : T3 = τ.reverse ++ [u] := by rw [hT3, List.reverse_cons]
    have hch : chain R T3 = chain R τ.reverse ++ R t' u := by
      rw [hT3eq, chain_append_single τ.reverse t' u hτr]
    refine ⟨?_, _, hch⟩
    rw [hch, List.getLast?_append_of_ne_nil _ (rung_ne hR hut.symm), rev hR hut,
      List.getLast?_reverse]
end c6c
end SPGT.S58I
open StrongPerfectGraph.Main SPGT
namespace SPGT.S58I
section c6d
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem mem_edge (hR : IsAppearance J G R) {z zb v1 v2 : W} (hz : J.Adj z zb)
    (hzz : s(z, zb) = s(v1, v2)) (x : V) : x ∈ R z zb ↔ x ∈ R v1 v2 := by
  rcases sym2_cases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact mem_rev hR hz.symm
theorem hole4 [Fintype V] [DecidableEq V] (hG : IsBerge G) (hR : IsAppearance J G R)
    {P : List V} (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) {p1 pn : V}
    (hp1 : P.head? = some p1) (hpn : P.getLast? = some pn) (hp1n : p1 ≠ pn)
    (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hint : ∀ z ∈ P, z ≠ p1 → z ≠ pn → ∀ x ∈ appVerts J R, ¬ G.Adj z x)
    {u v1 v2 : W} (hp1A : ∀ x ∈ appVerts J R, G.Adj p1 x → x ∈ appN J R u)
    (hpnA : ∀ x ∈ appVerts J R, G.Adj pn x → x ∈ R v1 v2) (h12 : J.Adj v1 v2) (hu1 : u ≠ v1)
    (hu2 : u ≠ v2) {z zb : W} (hz : J.Adj z zb) (hzz : s(z, zb) = s(v1, v2))
    {tr : List W} (htr : Trk J tr) (htr0 : tr.head? = some u) (htr1 : tr.getLast? = some z)
    (hzb : zb ∉ tr) {j : ℕ} (hj : j < (R z zb).length)
    (hpnj : ∀ y ∈ (R z zb).take (j + 1), G.Adj pn y ↔ y = (R z zb)[j])
    {pre : List V}
    (hpre : (pre = [] ∧ ∀ h, (chain R tr).head? = some h → G.Adj p1 h) ∨
      ∃ a, pre = [a] ∧ G.Adj p1 a ∧ a ∈ appN J R u ∧
        (∀ h, (chain R tr).head? = some h → ¬ G.Adj p1 h) ∧
        a ∉ chain R tr ++ (R z zb).take (j + 1) ∧
        ∀ x ∈ chain R tr ++ (R z zb).take (j + 1), G.Adj a x ↔ (chain R tr).head? = some x) :
    Even (P.length + (pre.length + ((chain R tr).length + (j + 1)))) := by
  classical
  have memR := mem_edge hR hz hzz
  have huz : u ≠ z := by
    rcases sym2_cases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu1
    · exact hu2
  have huzb : u ≠ zb := by
    rcases sym2_cases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu2
    · exact hu1
  have htrl : 2 ≤ tr.length := two_le_of_ne htr0 htr1 huz
  have hzbm : zb ∉ tr := hzb
  have hT' : Trk J (tr ++ [zb]) := Trk.append_single htr hzb (by
    intro a ha; rw [htr1] at ha; rw [← Option.some_inj.mp ha]; exact hz)
  have hE : chain R (tr ++ [zb]) = chain R tr ++ R z zb := chain_append_single tr z zb htr1
  have hCeq : chain R tr ++ (R z zb).take (j + 1) =
      (chain R (tr ++ [zb])).take ((chain R tr).length + (j + 1)) := by
    rw [hE, List.take_append]; simp
  have ipC' : IsInducedPath G (chain R tr ++ (R z zb).take (j + 1)) := by
    rw [hCeq]
    exact ip_take (chain_ip hR _ hT' (by simp; omega)) (by omega)
  have ipch : IsInducedPath G (chain R tr) := chain_ip hR _ htr htrl
  obtain ⟨h0, hh0⟩ : ∃ h0, (chain R tr).head? = some h0 := ⟨_, List.head?_eq_some_head ipch.1⟩
  have hC'h : (chain R tr ++ (R z zb).take (j + 1)).head? = some h0 := by
    rw [head_append_ne (mem_of_head hh0)]; exact hh0
  have htakej : ((R z zb).take (j + 1)).getLast? = some (R z zb)[j] := by
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_take]
    rw [List.getElem?_take, if_pos (by omega)]
    have e : min (j + 1) (R z zb).length - 1 = j := by omega
    rw [e, List.getElem?_eq_getElem hj]
  have htakene : (R z zb).take (j + 1) ≠ [] := by
    intro h; rw [h] at htakej; simp at htakej
  have hC'l : (chain R tr ++ (R z zb).take (j + 1)).getLast? = some (R z zb)[j] := by
    rw [List.getLast?_append_of_ne_nil _ htakene]; exact htakej
  have hch : ∀ x ∈ chain R tr, x ∉ R v1 v2 := fun x hx hx' =>
    chain_noedge hR htr hz (Or.inr hzb) x hx ((memR x).mpr hx')
  have hC'A : ∀ x ∈ chain R tr ++ (R z zb).take (j + 1), x ∈ appVerts J R := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact cf_app hR htr x hx
    · exact appVerts_of hR hz (List.mem_of_mem_take hx)
  have hNuR : ∀ x ∈ R z zb, x ∉ appN J R u := by
    intro x hx hxN
    rcases appN_end hR hz hx hxN with h | h
    · exact huz h
    · exact huzb h
  have p1C' : ∀ y ∈ chain R tr ++ (R z zb).take (j + 1), G.Adj p1 y → y = h0 := by
    intro y hy hadj
    have hyN := hp1A y (hC'A y hy) hadj
    rcases List.mem_append.mp hy with hy | hy
    · exact Option.some_inj.mp ((chain_N_head' hR htr htr0 hy hyN).symm.trans hh0)
    · exact absurd hyN (hNuR y (List.mem_of_mem_take hy))
  have pnC' : ∀ y ∈ chain R tr ++ (R z zb).take (j + 1), G.Adj pn y ↔ y = (R z zb)[j] := by
    intro y hy
    rcases List.mem_append.mp hy with hy' | hy'
    · constructor
      · intro h; exact absurd (hpnA y (hC'A y hy) h) (hch y hy')
      · rintro rfl
        exact absurd ((memR _).mp (List.getElem_mem hj)) (hch _ hy')
    · exact hpnj y hy'
  obtain ⟨C, hCdef, ipC, hCA, p1C, hCl, -, pnC⟩ : ∃ C, C = pre ++ (chain R tr ++ (R z zb).take (j + 1)) ∧
      IsInducedPath G C ∧ (∀ x ∈ C, x ∈ appVerts J R) ∧
      (∀ y ∈ C, G.Adj p1 y ↔ C.head? = some y) ∧ C.getLast? = some (R z zb)[j] ∧
      (∀ y ∈ C, G.Adj p1 y → True) ∧ (∀ y ∈ C, G.Adj pn y ↔ y = (R z zb)[j]) := by
    rcases hpre with ⟨rfl, hp1h⟩ | ⟨a, rfl, hp1a, haN, hnh, ha1, ha2⟩
    · refine ⟨_, rfl, ipC', hC'A, ?_, hC'l, fun _ _ _ => trivial, pnC'⟩
      intro y hy
      simp only [List.nil_append] at hy ⊢
      rw [hC'h]
      constructor
      · intro h; rw [p1C' y hy h]
      · intro h; cases Option.some_inj.mp h; exact hp1h _ hh0
    · have haA : a ∈ appVerts J R := by
        obtain ⟨d, hd, -, hh⟩ := appN_mem hR haN
        exact appVerts_of hR hd (mem_of_head hh)
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, fun _ _ _ => trivial, ?_⟩
      · show IsInducedPath G (a :: _)
        apply ip_cons ipC' ha1
        intro x hx; rw [ha2 x hx, hC'h, hh0]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact haA
        · exact hC'A x hx
      · intro y hy
        show _ ↔ (a :: _).head? = some y
        simp only [List.head?_cons, Option.some.injEq]
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [hp1a]
        · constructor
          · intro h
            have := p1C' y hy h; subst this
            exact absurd h (hnh _ hh0)
          · rintro rfl; exact hp1a
      · rw [List.getLast?_append_of_ne_nil _ ipC'.1]; exact hC'l
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · constructor
          · intro h
            have := (memR _).mpr (hpnA y haA h)
            exact absurd haN (hNuR y this)
          · intro h
            have hm : y ∈ R z zb := h ▸ List.getElem_mem hj
            exact absurd haN (hNuR y hm)
        · exact pnC' y hy
  have hCl' : C.length = pre.length + ((chain R tr).length + (j + 1)) := by
    rw [hCdef]; simp [List.length_append, List.length_take]; omega
  have key := hole_even hG hP (ip_reverse ipC) (fun x hx hx' =>
    hPd x hx (hCA x (List.mem_reverse.mp hx')))
    (by
      intro x hx y hy
      rw [List.mem_reverse] at hy
      rw [List.head?_reverse, List.getLast?_reverse, hCl]
      by_cases hx1 : x = p1
      · subst hx1
        rw [hp1, (p1C y hy)]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · rw [hpn] at h1; exact absurd (Option.some_inj.mp h1).symm hp1n
          · exact h2
      by_cases hxn : x = pn
      · subst hxn
        rw [hpn, pnC y hy]
        constructor
        · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
        · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
          · exact (Option.some_inj.mp h2).symm
          · rw [hp1] at h1; exact absurd (Option.some_inj.mp h1) hp1n
      · constructor
        · intro h; exact absurd h (hint x hx hx1 hxn y (hCA y hy))
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · rw [hpn] at h1; exact absurd (Option.some_inj.mp h1).symm hxn
          · rw [hp1] at h1; exact absurd (Option.some_inj.mp h1).symm hx1)
    (by rw [List.length_reverse, hCl']; have := ipch.1; have := List.length_pos_iff.mpr this; omega)
  rw [List.length_reverse, hCl'] at key
  exact key
end c6d
end SPGT.S58I
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace SPGT.S58I
section c6e
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem mem_take_of_lt {l : List V} {i n : ℕ} (hi : i < l.length) (hn : i < n) : l[i] ∈ l.take n := by
  have h : i < (l.take n).length := by simp; omega
  have := List.getElem_mem h
  rwa [List.getElem_take] at this
theorem mem_drop_of_le {l : List V} {i n : ℕ} (hi : i < l.length) (hn : n ≤ i) : l[i] ∈ l.drop n := by
  have h : i - n < (l.drop n).length := by simp; omega
  have := List.getElem_mem h
  rw [List.getElem_drop] at this
  have e : n + (i - n) = i := by omega
  simp only [e] at this
  exact this
theorem two_in_N [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    (b : W) (r : V) : ∃ x x', x ∈ appN J R b ∧ x' ∈ appN J R b ∧ x ≠ x' ∧ x ≠ r ∧ x' ≠ r := by
  obtain ⟨z, hzb, -, -⟩ := exists_out3 hJ b b b
  obtain ⟨y1, h1, -, -⟩ := nbr_avoid hJ b z z hzb.symm hzb.symm
  obtain ⟨y2, h2, h21, -⟩ := nbr_avoid hJ b y1 y1 h1.ne h1.ne
  obtain ⟨y3, h3, h31, h32⟩ := nbr_avoid hJ b y1 y2 h1.ne h2.ne
  obtain ⟨a1, ha1⟩ : ∃ a, (R b y1).head? = some a := ⟨_, List.head?_eq_some_head (rung_ne hR h1)⟩
  obtain ⟨a2, ha2⟩ : ∃ a, (R b y2).head? = some a := ⟨_, List.head?_eq_some_head (rung_ne hR h2)⟩
  obtain ⟨a3, ha3⟩ : ∃ a, (R b y3).head? = some a := ⟨_, List.head?_eq_some_head (rung_ne hR h3)⟩
  have dist : ∀ {c d : W} {x y : V}, J.Adj b c → J.Adj b d → c ≠ d → (R b c).head? = some x →
      (R b d).head? = some y → x ≠ y := by
    intro c d x y hc hd hcd hx hy hxy
    subst hxy
    rcases sym2_cases (same_edge hR hc hd (mem_of_head hx) (mem_of_head hy)) with ⟨-, h⟩ | ⟨h, -⟩
    · exact hcd h
    · exact hd.ne h
  have n1 := headN hR h1 ha1
  have n2 := headN hR h2 ha2
  have n3 := headN hR h3 ha3
  have d12 := dist h1 h2 h21.symm ha1 ha2
  have d13 := dist h1 h3 h31.symm ha1 ha3
  have d23 := dist h2 h3 h32.symm ha2 ha3
  by_cases e1 : a1 = r
  · subst e1; exact ⟨a2, a3, n2, n3, d23, d12.symm, d13.symm⟩
  by_cases e2 : a2 = r
  · subst e2; exact ⟨a1, a3, n1, n3, d13, d12, d23.symm⟩
  · exact ⟨a1, a2, n1, n2, d12, e1, e2⟩
theorem NN (hR : IsAppearance J G R) {b u : W} {x1 x2 : V} (hne : x1 ≠ x2)
    (h1b : x1 ∈ appN J R b) (h2b : x2 ∈ appN J R b) (h1u : x1 ∈ appN J R u)
    (h2u : x2 ∈ appN J R u) : b = u := by
  by_contra hbu
  obtain ⟨c1, hbc1, hx1, hh1⟩ := appN_mem hR h1b
  obtain ⟨c2, hbc2, hx2, hh2⟩ := appN_mem hR h2b
  rcases appN_end hR hbc1 hx1 h1u with h | h
  · exact hbu h.symm
  rcases appN_end hR hbc2 hx2 h2u with h' | h'
  · exact hbu h'.symm
  subst h; subst h'
  rw [hh1] at hh2
  exact hne (Option.some_inj.mp hh2)
theorem single_N [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {e y0 : V} (hE : ∀ x ∈ appVerts J R, G.Adj e x → x = y0) (b : W) (r : V) :
    ¬ ∀ x ∈ appN J R b, x ≠ r → G.Adj e x := by
  intro h
  obtain ⟨x, x', hx, hx', hne, hxr, hx'r⟩ := two_in_N hJ hR b r
  have A : ∀ x ∈ appN J R b, x ∈ appVerts J R := by
    intro x hx; obtain ⟨d, hd, hxd, -⟩ := appN_mem hR hx; exact appVerts_of hR hd hxd
  exact hne ((hE x (A x hx) (h x hx hxr)).trans (hE x' (A x' hx') (h x' hx' hx'r)).symm)
theorem single_H [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {e y0 : V} (hE : ∀ x ∈ appVerts J R, G.Adj e x → x = y0) (c : W ⊕ (W × W × ℕ))
    (hc : IsHVertex J R c) : ¬ ∀ x ∈ HDelta J R c, G.Adj e x := by
  intro h
  rcases c with b | ⟨a, b, k⟩
  · exact single_N hJ hR hE b y0 (fun x hx _ => h x hx)
  · obtain ⟨hab, hk⟩ := hc
    have nd := (rung_ip hR hab).2.1
    have m1 : (R a b)[k] ∈ HDelta J R (Sum.inr (a, b, k)) := by
      show _ ∨ _; left; exact List.getElem?_eq_getElem (by omega)
    have m2 : (R a b)[k+1] ∈ HDelta J R (Sum.inr (a, b, k)) := by
      show _ ∨ _; right; exact List.getElem?_eq_getElem (by omega)
    have e1 := hE _ (appVerts_of hR hab (List.getElem_mem _)) (h _ m1)
    have e2 := hE _ (appVerts_of hR hab (List.getElem_mem _)) (h _ m2)
    have := (nd.getElem_inj_iff).mp (e1.trans e2.symm)
    omega
theorem no_out [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {P : List V} {p1 pn : V} (hp1 : P.head? = some p1) (hpn : P.getLast? = some pn)
    (hp1n : p1 ≠ pn) {u v1 v2 : W} (h12 : J.Adj v1 v2) (hu1 : u ≠ v1) (hu2 : u ≠ v2) {y0 : V}
    (hy0 : y0 ∈ R v1 v2) (hE : ∀ x ∈ appVerts J R, G.Adj pn x → x = y0)
    (hp1A : ∀ x ∈ appVerts J R, G.Adj p1 x → x ∈ appN J R u) :
    ¬ Outcome58 J G R P ∧ ¬ Outcome58 J G R P.reverse := by
  have hA : ∀ x ∈ appN J R u, x ∈ appVerts J R := by
    intro x hx; obtain ⟨d, hd, hxd, -⟩ := appN_mem hR hx; exact appVerts_of hR hd hxd
  have hAb : ∀ b, ∀ x ∈ appN J R b, x ∈ appVerts J R := by
    intro b x hx; obtain ⟨d, hd, hxd, -⟩ := appN_mem hR hx; exact appVerts_of hR hd hxd
  constructor
  · rintro ⟨q1, q2, hq1, hq2, H⟩
    rw [hp1] at hq1; rw [hpn] at hq2
    cases Option.some_inj.mp hq1; cases Option.some_inj.mp hq2
    rcases H with ⟨c1, c2, -, hc2, -, -, hall2, -⟩ |
        ⟨b1, b2, r1, r2, hb, hr1, hr2, hA' | hB | hC | hD⟩
    · exact single_H hJ hR hE c2 hc2 hall2
    · obtain ⟨hcomp, ⟨x, hxR, -, hxadj⟩, -⟩ := hA'
      have hx0 := hE x (appVerts_of hR hb hxR) hxadj
      subst hx0
      obtain ⟨x1, x2, h1, h2, hne, h1r, h2r⟩ := two_in_N hJ hR b1 r1
      have hb1u := NN hR hne h1 h2 (hp1A x1 (hAb b1 x1 h1) (hcomp x1 h1 h1r))
        (hp1A x2 (hAb b1 x2 h2) (hcomp x2 h2 h2r))
      subst hb1u
      rcases sym2_cases (same_edge hR hb h12 hxR hy0) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hu1 h
      · exact hu2 h
    · exact single_N hJ hR hE b2 r2 hB.2.1
    · exact hp1n hC.1
    · exact single_N hJ hR hE b2 r2 hD.2.2.1
  · rintro ⟨q1, q2, hq1, hq2, H⟩
    rw [List.head?_reverse, hpn] at hq1; rw [List.getLast?_reverse, hp1] at hq2
    cases Option.some_inj.mp hq1; cases Option.some_inj.mp hq2
    rcases H with ⟨c1, c2, hc1, -, -, hall1, -, -⟩ |
        ⟨b1, b2, r1, r2, hb, hr1, hr2, hA' | hB | hC | hD⟩
    · exact single_H hJ hR hE c1 hc1 hall1
    · exact single_N hJ hR hE b1 r1 hA'.1
    · exact single_N hJ hR hE b1 r1 hB.1
    · exact hp1n hC.1.symm
    · exact single_N hJ hR hE b1 r1 hD.2.1
theorem side (hR : IsAppearance J G R) {v1 v2 : W} (h12 : J.Adj v1 v2) {pn : V} {k : ℕ}
    (hk : k + 1 < (R v1 v2).length)
    (hK : ∀ i (hi : i < (R v1 v2).length), G.Adj pn (R v1 v2)[i] ↔ (i = k ∨ i = k + 1))
    (col : W → ZMod 2) (hcol : col v1 + col v2 = ((R v1 v2).length : ZMod 2))
    {z zb : W} (hzz : s(z, zb) = s(v1, v2)) :
    ∃ j, ∃ hj : j + 1 < (R z zb).length,
      (∀ y ∈ (R z zb).take (j + 1), G.Adj pn y ↔ y = (R z zb)[j]) ∧
      col z + (j : ZMod 2) = col v1 + k := by
  have nd := (rung_ip hR h12).2.1
  rcases sym2_cases hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨k, by omega, ?_, rfl⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take] at hi
    rw [List.getElem_take, hK i (by omega)]
    rw [nd.getElem_inj_iff]
    omega
  · have hrev : R z zb = (R zb z).reverse := rev hR h12
    set L := (R zb z).length with hL
    have hlen : (R z zb).length = L := by rw [hrev, List.length_reverse]
    refine ⟨L - 2 - k, by omega, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_take] at hi
      rw [List.getElem_take]
      have e1 : ∀ (t : ℕ) (ht : t < (R z zb).length), (R z zb)[t] = (R zb z)[L - 1 - t]'(by omega) := by
        intro t ht; simp only [hrev, List.getElem_reverse]; rfl
      rw [e1 i (by omega), e1 _ (by omega), hK _ (by omega), nd.getElem_inj_iff]
      omega
    · obtain ⟨jj, hjj⟩ : ∃ jj, L = jj + 2 + k := ⟨L - 2 - k, by omega⟩
      have e : L - 2 - k = jj := by omega
      rw [e]
      have hc : col zb + col z = (jj : ZMod 2) + 2 + k := by rw [hcol, hjj]; push_cast; ring
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination hc + ((jj : ZMod 2) - col zb + 1) * h2
theorem frame_contra [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {P : List V} (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) {p1 pn : V}
    (hp1 : P.head? = some p1) (hpn : P.getLast? = some pn) (hpnd : pn ∉ P.dropLast)
    (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hint : ∀ z ∈ P, z ≠ p1 → z ≠ pn → ∀ x ∈ appVerts J R, ¬ G.Adj z x)
    {u v1 v2 t' : W} (hp1A : ∀ x ∈ appVerts J R, G.Adj p1 x → x ∈ appN J R u)
    (hpnA : ∀ x ∈ appVerts J R, G.Adj pn x → x ∈ R v1 v2) (h12 : J.Adj v1 v2) (hu1 : u ≠ v1)
    (hu2 : u ≠ v2) (hut : J.Adj u t') (ht2 : t' ≠ v2)
    (hp1t : ∀ a, (R u t').head? = some a → G.Adj p1 a)
    (hcase : (∃ x ∈ R v1 v2, ∃ y ∈ R v1 v2, x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj pn x ∧ G.Adj pn y) ∨
      (∃ r ∈ R v1 v2, r ∉ appN J R v1 ∧ r ∉ appN J R v2 ∧ G.Adj pn r ∧
        ∀ x ∈ R v1 v2, G.Adj pn x → x = r)) : False := by
  classical
  obtain ⟨w, T1, T2, T3, hT1, hT2, hT3, h1w, h2w, h3w, h1e, h2e, h3e, h12', h13', h23', hv2T1,
    hwu, hc2, hlast, -⟩ := frame_exists (R := R) hJ hR h12 hu1 hu2 hut ht2
  have hp1c : ∀ c3, (chain R T3).getLast? = some c3 → G.Adj p1 c3 := by
    intro c3 h; rw [hlast] at h; exact hp1t c3 h
  have ip0 : IsInducedPath G (R v1 v2) := rung_ip hR h12
  have nd0 : (R v1 v2).Nodup := ip0.2.1
  have hpnP : pn = P[P.length - 1]'(by omega) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hpn
    exact (Option.some_inj.mp hpn).symm
  rcases hcase with ⟨x, hx, y, hy, hxy, hnxy, hpx, hpy⟩ | ⟨r, hr, hr1, hr2, hpr, huniq⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy
    have main : ∀ a b (ha : a < (R v1 v2).length) (hb : b < (R v1 v2).length), a + 2 ≤ b →
        G.Adj pn (R v1 v2)[a] → G.Adj pn (R v1 v2)[b] → False := by
      intro a b ha hb hab hpa hpb
      have hQ : IsInducedPath G P.dropLast := by
        rw [List.dropLast_eq_take]; exact ip_take hP (by omega)
      have hQh : P.dropLast.head? = some p1 := by
        rw [List.dropLast_eq_take, List.head?_take, if_neg (by omega)]; exact hp1
      refine frame_link hG hR h12 hu1 hu2 hwu hT1 hT2 hT3 h1w h2w h3w h1e h2e h3e h12' h13' h23'
        hv2T1 hc2 (i' := a + 1) (j' := b) (by omega) (by omega) (by omega) hQ hQh
        (fun q hq => hPd q (List.dropLast_subset _ hq)) ?_ hp1c hpnA ?_ ?_ ?_
      · intro q hq x hxA hqx
        by_cases hq1 : q = p1
        · subst hq1; exact Or.inl ⟨rfl, hp1A x hxA hqx⟩
        · exact absurd hqx (hint q (List.dropLast_subset _ hq) hq1
            (fun h => hpnd (h ▸ hq)) x hxA)
      · exact ⟨(R v1 v2)[a], List.mem_append_right _ (mem_take_of_lt ha (by omega)), hpa⟩
      · exact ⟨(R v1 v2)[b], List.mem_append_right _ (List.mem_reverse.mpr (mem_drop_of_le hb le_rfl)), hpb⟩
      · refine ⟨P[P.length - 2]'(by omega), List.mem_append_right _ ?_, ?_⟩
        · rw [List.dropLast_eq_take]; exact mem_take_of_lt (by omega) (by omega)
        · rw [hpnP, ip_adj_idx hP (by omega) (by omega)]; omega
    have hab : a ≠ b := fun h => hxy (by subst h; rfl)
    have hnab : ¬ (a + 1 = b ∨ b + 1 = a) := fun h => hnxy ((ip_adj_idx ip0 ha hb).mpr h)
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact main a b ha hb (by omega) hpx hpy
    · exact main b a hb ha (by omega) hpy hpx
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hr1 (headN hR h12 (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk]))
    have hkm : k + 1 ≠ (R v1 v2).length := by
      intro h
      exact hr2 (lastN hR h12 (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega))
    refine frame_link hG hR h12 hu1 hu2 hwu hT1 hT2 hT3 h1w h2w h3w h1e h2e h3e h12' h13' h23'
      hv2T1 hc2 (i' := k) (j' := k + 1) (by omega) (by omega) (by omega) hP hp1 hPd ?_ hp1c
      (v := (R v1 v2)[k]) ?_ ?_ ?_ ?_
    · intro q hq x hxA hqx
      by_cases hq1 : q = p1
      · subst hq1; exact Or.inl ⟨rfl, hp1A x hxA hqx⟩
      by_cases hqn : q = pn
      · subst hqn
        have hxR := hpnA x hxA hqx
        have := huniq x hxR hqx
        subst this
        refine Or.inr ⟨hxR, fun h => take_drop_disj nd0 le_rfl _ h (mem_drop_of_le hk le_rfl),
          fun h => take_drop_disj nd0 le_rfl _ (mem_take_of_lt hk (by omega)) h⟩
      · exact absurd hqx (hint q hq hq1 hqn x hxA)
    · intro x hxA hrx
      by_contra hxR
      obtain ⟨c, d, hcd, hxc⟩ := hxA
      have hne : s(v1, v2) ≠ s(c, d) := by
        intro he
        exact hxR ((mem_edge hR hcd he.symm x).mp hxc)
      obtain ⟨t, ht, -, hrN, -⟩ := adj_cross hR h12 hcd hne (List.getElem_mem hk) hxc hrx
      rcases ht with rfl | rfl
      · exact hr1 hrN
      · exact hr2 hrN
    · refine ⟨(R v1 v2)[k - 1], List.mem_append_right _ (mem_take_of_lt (by omega) (by omega)), ?_⟩
      rw [ip_adj_idx ip0 hk (by omega)]; omega
    · refine ⟨(R v1 v2)[k + 1], List.mem_append_right _ (List.mem_reverse.mpr (mem_drop_of_le (by omega) le_rfl)), ?_⟩
      rw [ip_adj_idx ip0 hk (by omega)]; omega
    · exact ⟨pn, List.mem_append_right _ (mem_of_last hpn), hpr.symm⟩
end c6e
end SPGT.S58I
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace SPGT.S58I
section c7a
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem frame_link2 [Fintype V] [DecidableEq V] (hG : IsBerge G) (hR : IsAppearance J G R)
    {v1 v2 w : W} (h12 : J.Adj v1 v2)
    {T1 T2 T3 : List W} (hT1 : Trk J T1) (hT2 : Trk J T2) (hT3 : Trk J T3)
    (h1w : T1.head? = some w) (h2w : T2.head? = some w) (h3w : T3.head? = some w)
    (h1e : T1.getLast? = some v1) (h2e : T2.getLast? = some v2) (hT3l : 2 ≤ T3.length)
    (h12' : ∀ x ∈ T1, x ∈ T2 → x = w) (h13' : ∀ x ∈ T1, x ∈ T3 → x = w)
    (h23' : ∀ x ∈ T2, x ∈ T3 → x = w) (hv2T1 : v2 ∉ T1)
    (hc2 : ∀ x ∈ chain R T2, x ∉ R v1 v2)
    {i' j' : ℕ} (hi' : 1 ≤ i') (hij : i' + 1 ≤ j') (hj' : j' + 1 ≤ (R v1 v2).length)
    {n3 : ℕ} (hn3 : 1 ≤ n3) {c3 : V} (hc3l : ((chain R T3).take n3).getLast? = some c3)
    {Q : List V} {qh : V} (hQ : IsInducedPath G Q) (hQh : Q.head? = some qh)
    (hQd : ∀ q ∈ Q, q ∉ appVerts J R)
    (hQa : ∀ q ∈ Q, ∀ x, (x ∈ chain R T1 ++ (R v1 v2).take i' ∨
      x ∈ chain R T2 ++ ((R v1 v2).drop j').reverse ∨ x ∈ (chain R T3).take n3) →
      G.Adj q x → q = qh ∧ x = c3)
    (hqc : G.Adj qh c3)
    {v : V} (hv : ∀ x ∈ appVerts J R, G.Adj v x → x ∈ R v1 v2)
    (hv1 : ∃ x ∈ chain R T1 ++ (R v1 v2).take i', G.Adj v x)
    (hv2 : ∃ x ∈ chain R T2 ++ ((R v1 v2).drop j').reverse, G.Adj v x)
    (hv3 : ∃ x ∈ (chain R T3).take n3 ++ Q, G.Adj v x) : False := by
  classical
  set R0 := R v1 v2 with hR0
  have ip0 : IsInducedPath G R0 := rung_ip hR h12
  have nd0 : R0.Nodup := ip0.2.1
  obtain ⟨y0, hy0⟩ : ∃ y0, R0.head? = some y0 := ⟨_, List.head?_eq_some_head ip0.1⟩
  obtain ⟨ym, hym⟩ : ∃ ym, R0.getLast? = some ym := ⟨_, List.getLast?_eq_some_getLast ip0.1⟩
  have hymN : ym ∈ appN J R v2 := lastN hR h12 hym
  have N1R : ∀ x ∈ R0, x ∈ appN J R v1 → x = y0 := fun x hx hxN =>
    (Option.some_inj.mp (((memN hR h12 hx).mp hxN).symm.trans hy0))
  have N2R : ∀ x ∈ R0, x ∈ appN J R v2 → x = ym := fun x hx hxN =>
    (Option.some_inj.mp (((memN' hR h12 hx).mp hxN).symm.trans hym))
  have y0L2 : y0 ∉ R0.drop j' := notmem_drop_head nd0 hy0 (by omega)
  have ymL1 : ym ∉ R0.take i' := notmem_take_last nd0 hym (by omega)
  have hv1T1 : v1 ∈ T1 := mem_of_last h1e
  have hwT1 : w ∈ T1 := mem_of_head h1w
  have hwv2 : w ≠ v2 := fun h => hv2T1 (h ▸ hwT1)
  have hv2T3 : v2 ∉ T3 := fun h => hv2T1 (h23' v2 (mem_of_last h2e) h ▸ hwT1)
  have hc1 : ∀ x ∈ chain R T1, x ∉ R0 := chain_noedge hR hT1 h12 (Or.inr hv2T1)
  have hc3' : ∀ x ∈ chain R T3, x ∉ R0 := chain_noedge hR hT3 h12 (Or.inr hv2T3)
  have hT2l : 2 ≤ T2.length := two_le_of_ne h2w h2e hwv2
  have hL2m : ∀ x ∈ (R0.drop j').reverse, x ∈ R0 := fun x hx =>
    List.mem_of_mem_drop (List.mem_reverse.mp hx)
  have hL1m : ∀ x ∈ R0.take i', x ∈ R0 := fun x hx => List.mem_of_mem_take hx
  have hA0 : ∀ x ∈ R0, x ∈ appVerts J R := fun x hx => appVerts_of hR h12 hx
  have hT1e : Trk J (T1 ++ [v2]) := Trk.append_single hT1 hv2T1 (by
    intro a ha; rw [h1e] at ha; rw [← Option.some_inj.mp ha]; exact h12)
  have hT1e0 : (T1 ++ [v2]).head? = some w := by rw [head_append_ne hwT1]; exact h1w
  have hE1 : chain R (T1 ++ [v2]) = chain R T1 ++ R0 := chain_append_single T1 v1 v2 h1e
  have hP1eq : chain R T1 ++ R0.take i' =
      (chain R (T1 ++ [v2])).take ((chain R T1).length + i') := by
    rw [hE1, List.take_append]; simp
  have hE1ip : IsInducedPath G (chain R (T1 ++ [v2])) :=
    chain_ip hR _ hT1e (by simp; exact List.length_pos_iff.mpr (List.ne_nil_of_mem hwT1))
  have ip1 : IsInducedPath G (chain R T1 ++ R0.take i') := by
    rw [hP1eq]; exact ip_take hE1ip (by omega)
  obtain ⟨h1, hh1⟩ : ∃ h1, (chain R T1 ++ R0.take i').head? = some h1 :=
    ⟨_, List.head?_eq_some_head ip1.1⟩
  have hh1E : (chain R (T1 ++ [v2])).head? = some h1 := by
    rw [hP1eq, List.head?_take, if_neg (by omega)] at hh1; exact hh1
  have h1N : h1 ∈ appN J R w := chain_head_mem hR hT1e hT1e0 hh1E
  have P1N : ∀ x ∈ chain R T1 ++ R0.take i', x ∈ appN J R w → x = h1 := by
    intro x hx hxN
    have hxE : x ∈ chain R (T1 ++ [v2]) := by
      rw [hE1]; rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hL1m x h)
    exact Option.some_inj.mp ((chain_N_head' hR hT1e hT1e0 hxE hxN).symm.trans hh1E)
  have ipC2 : IsInducedPath G (chain R T2) := chain_ip hR _ hT2 hT2l
  have ipL2 : IsInducedPath G (R0.drop j').reverse := ip_reverse (ip_drop ip0 (by omega))
  have hL2h : (R0.drop j').reverse.head? = some ym := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega)]; exact hym
  have ip2 : IsInducedPath G (chain R T2 ++ (R0.drop j').reverse) := by
    apply ip_append ipC2 ipL2 (fun x hx hx' => hc2 x hx (hL2m x hx'))
    intro x hx y hy
    rw [hL2h]
    constructor
    · intro hxy
      obtain ⟨t, ht, htT, hxN, hyN⟩ := cross hR hT2 h12 hx (hc2 x hx) (hL2m y hy) hxy
      rcases ht with rfl | rfl
      · exact absurd (N1R y (hL2m y hy) hyN ▸ List.mem_reverse.mp hy) y0L2
      · exact ⟨chain_N_last hR T2 hT2 t h2e x hx hxN, by rw [N2R y (hL2m y hy) hyN]⟩
    · rintro ⟨h1', h2'⟩
      cases Option.some_inj.mp h2'
      exact adjN hR (chain_last_N hR T2 hT2 v2 h2e x h1') hymN
        (fun h => hc2 x hx (h ▸ mem_of_last hym))
  obtain ⟨h2, hh2⟩ : ∃ h2, (chain R T2).head? = some h2 := ⟨_, List.head?_eq_some_head ipC2.1⟩
  have hh2P : (chain R T2 ++ (R0.drop j').reverse).head? = some h2 := by
    rw [head_append_ne (mem_of_head hh2)]; exact hh2
  have h2N : h2 ∈ appN J R w := chain_head_mem hR hT2 h2w hh2
  have h2R : h2 ∉ R0 := hc2 h2 (mem_of_head hh2)
  have h2A : h2 ∈ appVerts J R := cf_app hR hT2 h2 (mem_of_head hh2)
  have ipCh3 : IsInducedPath G (chain R T3) := chain_ip hR _ hT3 hT3l
  have hC3m : ∀ x ∈ (chain R T3).take n3, x ∈ chain R T3 := fun x hx => List.mem_of_mem_take hx
  have ipC3 : IsInducedPath G ((chain R T3).take n3) := ip_take ipCh3 (by omega)
  have ip3 : IsInducedPath G ((chain R T3).take n3 ++ Q) := by
    apply ip_append ipC3 hQ (fun x hx hx' => hQd x hx' (cf_app hR hT3 x (hC3m x hx)))
    intro x hx q hq
    rw [hQh, hc3l]
    constructor
    · intro hxq
      obtain ⟨e1, e2⟩ := hQa q hq x (Or.inr (Or.inr hx)) hxq.symm
      subst e1; subst e2; exact ⟨rfl, rfl⟩
    · rintro ⟨h1', h2'⟩
      cases Option.some_inj.mp h1'; cases Option.some_inj.mp h2'
      exact hqc.symm
  obtain ⟨h3, hh3⟩ : ∃ h3, (chain R T3).head? = some h3 := ⟨_, List.head?_eq_some_head ipCh3.1⟩
  have hh3C : ((chain R T3).take n3).head? = some h3 := by
    rw [List.head?_take, if_neg (by omega)]; exact hh3
  have hh3P : ((chain R T3).take n3 ++ Q).head? = some h3 := by
    rw [head_append_ne (mem_of_head hh3C)]; exact hh3C
  have h3N : h3 ∈ appN J R w := chain_head_mem hR hT3 h3w hh3
  have h3R : h3 ∉ R0 := hc3' h3 (mem_of_head hh3)
  have h3A : h3 ∈ appVerts J R := cf_app hR hT3 h3 (mem_of_head hh3)
  have c12 := chains_w hR hT1 hT2 h1w h2w h12'
  have c13 := chains_w hR hT1 hT3 h1w h3w h13'
  have c23 := chains_w hR hT2 hT3 h2w h3w h23'
  have v1w2 : v1 ∈ T2 → v1 = w := h12' v1 hv1T1
  have v1w3 : v1 ∈ T3 → v1 = w := h13' v1 hv1T1
  have hc3m : c3 ∈ (chain R T3).take n3 := mem_of_last hc3l
  have d1C3 : ∀ x ∈ chain R T1 ++ R0.take i', x ∉ (chain R T3).take n3 := by
    intro x hx hx'
    rcases List.mem_append.mp hx with hx | hx
    · exact c13.1 x hx (hC3m x hx')
    · exact hc3' x (hC3m x hx') (hL1m x hx)
  have d2C3 : ∀ x ∈ chain R T2 ++ (R0.drop j').reverse, x ∉ (chain R T3).take n3 := by
    intro x hx hx'
    rcases List.mem_append.mp hx with hx | hx
    · exact c23.1 x hx (hC3m x hx')
    · exact hc3' x (hC3m x hx') (hL2m x hx)
  have key := link3 hG v ip1 ip2 ip3 hh1 hh2P hh3P
    (by 
      intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact c12.1 x hx hx'
      · exact hc1 x hx (hL2m x hx')
      · exact hc2 x hx' (hL1m x hx)
      · exact take_drop_disj nd0 (by omega) x hx (List.mem_reverse.mp hx'))
    (by 
      intro x hx hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact d1C3 x hx hx'
      · rcases List.mem_append.mp hx with hx | hx
        · exact hQd x hx' (cf_app hR hT1 x hx)
        · exact hQd x hx' (hA0 x (hL1m x hx)))
    (by 
      intro x hx hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact d2C3 x hx hx'
      · rcases List.mem_append.mp hx with hx | hx
        · exact hQd x hx' (cf_app hR hT2 x hx)
        · exact hQd x hx' (hA0 x (hL2m x hx)))
    (by 
      intro x hx y hy
      constructor
      · intro hxy
        rcases List.mem_append.mp hx with hx' | hx' <;> rcases List.mem_append.mp hy with hy' | hy'
        · have := (c12.2 x hx' y hy').mp hxy
          refine ⟨P1N x hx (chain_head_mem hR hT1 h1w this.1), Option.some_inj.mp (this.2.symm.trans hh2)⟩
        · exfalso
          obtain ⟨t, ht, htT, hxN, hyN⟩ := cross hR hT1 h12 hx' (hc1 x hx') (hL2m y hy') hxy
          rcases ht with rfl | rfl
          · exact y0L2 (N1R y (hL2m y hy') hyN ▸ List.mem_reverse.mp hy')
          · exact hv2T1 htT
        · obtain ⟨t, ht, htT, hyN, hxN⟩ := cross hR hT2 h12 hy' (hc2 y hy') (hL1m x hx') hxy.symm
          rcases ht with rfl | rfl
          · have := v1w2 htT; subst this
            exact ⟨P1N x hx hxN, Option.some_inj.mp ((chain_N_head' hR hT2 h2w hy' hyN).symm.trans hh2)⟩
          · exact absurd (N2R x (hL1m x hx') hxN ▸ hx') ymL1
        · exfalso
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx'
          obtain ⟨b, hb, hb'⟩ := List.getElem_of_mem (List.mem_reverse.mp hy')
          simp only [List.length_take, List.length_drop] at ha hb
          rw [List.getElem_take] at hxy
          rw [List.getElem_drop] at hb'
          rw [← hb', ip_adj_idx ip0] at hxy
          omega
      · rintro ⟨rfl, rfl⟩
        exact adjN hR h1N h2N (fun h => h2R (by
          subst h
          rcases List.mem_append.mp (mem_of_head hh1) with h' | h'
          · exact absurd (mem_of_head hh2) (c12.1 _ h')
          · exact hL1m _ h')))
    (by 
      intro x hx y hy
      constructor
      · intro hxy
        rcases List.mem_append.mp hy with hy' | hy'
        · rcases List.mem_append.mp hx with hx' | hx'
          · have := (c13.2 x hx' y (hC3m y hy')).mp hxy
            refine ⟨P1N x hx (chain_head_mem hR hT1 h1w this.1),
              Option.some_inj.mp (this.2.symm.trans hh3)⟩
          · obtain ⟨t, ht, htT, hyN, hxN⟩ :=
              cross hR hT3 h12 (hC3m y hy') (hc3' y (hC3m y hy')) (hL1m x hx') hxy.symm
            rcases ht with rfl | rfl
            · have := v1w3 htT; subst this
              exact ⟨P1N x hx hxN, Option.some_inj.mp
                ((chain_N_head' hR hT3 h3w (hC3m y hy') hyN).symm.trans hh3)⟩
            · exact absurd htT hv2T3
        · exfalso
          obtain ⟨-, rfl⟩ := hQa y hy' x (Or.inl hx) hxy.symm
          exact d1C3 _ hx hc3m
      · rintro ⟨rfl, rfl⟩
        exact adjN hR h1N h3N (fun h => h3R (by
          subst h
          rcases List.mem_append.mp (mem_of_head hh1) with h' | h'
          · exact absurd (mem_of_head hh3) (c13.1 _ h')
          · exact hL1m _ h')))
    (by 
      intro x hx y hy
      constructor
      · intro hxy
        rcases List.mem_append.mp hy with hy' | hy'
        · rcases List.mem_append.mp hx with hx' | hx'
          · have := (c23.2 x hx' y (hC3m y hy')).mp hxy
            exact ⟨Option.some_inj.mp (this.1.symm.trans hh2), Option.some_inj.mp (this.2.symm.trans hh3)⟩
          · exfalso
            obtain ⟨t, ht, htT, hyN, hxN⟩ :=
              cross hR hT3 h12 (hC3m y hy') (hc3' y (hC3m y hy')) (hL2m x hx') hxy.symm
            rcases ht with rfl | rfl
            · exact y0L2 (N1R x (hL2m x hx') hxN ▸ List.mem_reverse.mp hx')
            · exact hv2T3 htT
        · exfalso
          obtain ⟨-, rfl⟩ := hQa y hy' x (Or.inr (Or.inl hx)) hxy.symm
          exact d2C3 _ hx hc3m
      · rintro ⟨rfl, rfl⟩
        exact adjN hR h2N h3N (fun h => c23.1 _ (mem_of_head hh2) (h ▸ mem_of_head hh3)))
    hv1 hv2 hv3
  have nh2 : ¬ G.Adj v h2 := fun h => h2R (hv h2 h2A h)
  have nh3 : ¬ G.Adj v h3 := fun h => h3R (hv h3 h3A h)
  tauto
end c7a
end SPGT.S58I
open StrongPerfectGraph.Main SPGT SPGT.S58
namespace SPGT.S58I
section c7b
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem classify (hR : IsAppearance J G R) {a b : W} (hab : J.Adj a b) {e : V}
    (hex : ∃ x ∈ R a b, G.Adj e x) :
    (∃ k, ∃ hk : k + 1 < (R a b).length,
      ∀ i (hi : i < (R a b).length), G.Adj e (R a b)[i] ↔ (i = k ∨ i = k + 1)) ∨
    (∃ x ∈ R a b, ∃ y ∈ R a b, x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj e x ∧ G.Adj e y) ∨
    (∃ r ∈ R a b, r ∉ appN J R a ∧ r ∉ appN J R b ∧ G.Adj e r ∧
      ∀ x ∈ R a b, G.Adj e x → x = r) ∨
    (∃ c r, (c = a ∨ c = b) ∧ r ∈ R a b ∧ r ∈ appN J R c ∧ ∀ x ∈ R a b, G.Adj e x → x = r) := by
  classical
  have ip0 : IsInducedPath G (R a b) := rung_ip hR hab
  have nd0 : (R a b).Nodup := ip0.2.1
  let Kp : ℕ → Prop := fun i => ∃ h : i < (R a b).length, G.Adj e (R a b)[i]
  have hexK : ∃ i, Kp i := by
    obtain ⟨y, hy, hey⟩ := hex
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨i, hi, hey⟩
  have hkmin : Kp (Nat.find hexK) := Nat.find_spec hexK
  have hkminle : ∀ i, Kp i → Nat.find hexK ≤ i := fun i hi => Nat.find_min' hexK hi
  have hkmax : Kp (Nat.findGreatest Kp (R a b).length) :=
    Nat.findGreatest_spec (m := Nat.find hexK) (le_of_lt hkmin.1) hkmin
  have hkmaxge : ∀ i, Kp i → i ≤ Nat.findGreatest Kp (R a b).length :=
    fun i hi => Nat.le_findGreatest (le_of_lt hi.1) hi
  generalize Nat.find hexK = kmin at hkmin hkminle
  generalize Nat.findGreatest Kp (R a b).length = kmax at hkmax hkmaxge
  have hle : kmin ≤ kmax := hkmaxge _ hkmin
  obtain ⟨hkminL, hpkmin⟩ := hkmin
  obtain ⟨hkmaxL, hpkmax⟩ := hkmax
  have hRidx : ∀ x ∈ R a b, G.Adj e x →
      ∃ i, ∃ hi : i < (R a b).length, x = (R a b)[i] ∧ kmin ≤ i ∧ i ≤ kmax := by
    intro x hx hex
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, rfl, hkminle i ⟨hi, hex⟩, hkmaxge i ⟨hi, hex⟩⟩
  rcases (show kmin + 2 ≤ kmax ∨ kmax = kmin ∨ kmax = kmin + 1 by omega) with hc | hc | hc
  · right; left
    refine ⟨_, List.getElem_mem hkminL, _, List.getElem_mem hkmaxL, ?_, ?_, hpkmin, hpkmax⟩
    · intro h; have := (nd0.getElem_inj_iff).mp h; omega
    · rw [ip_adj_idx ip0]; omega
  · have hE : ∀ x ∈ R a b, G.Adj e x → x = (R a b)[kmin] := by
      intro x hx hex
      obtain ⟨i, hi, rfl, h1, h2⟩ := hRidx x hx hex
      have : i = kmin := by omega
      subst this; rfl
    by_cases hk0 : kmin = 0
    · right; right; right
      refine ⟨a, _, Or.inl rfl, List.getElem_mem hkminL, headN hR hab ?_, hE⟩
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [hk0]
    by_cases hkm : kmin + 1 = (R a b).length
    · right; right; right
      refine ⟨b, _, Or.inr rfl, List.getElem_mem hkminL, lastN hR hab ?_, hE⟩
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega
    right; right; left
    refine ⟨_, List.getElem_mem hkminL, ?_, ?_, hpkmin, hE⟩
    · intro h
      have := (memN hR hab (List.getElem_mem hkminL)).mp h
      rw [head_iff nd0] at this; exact hk0 this
    · intro h
      have := (memN' hR hab (List.getElem_mem hkminL)).mp h
      rw [last_iff nd0] at this; exact hkm this
  · left
    refine ⟨kmin, by omega, ?_⟩
    intro i hi
    constructor
    · intro h
      obtain ⟨i', hi', he, h1, h2⟩ := hRidx _ (List.getElem_mem hi) h
      have := (nd0.getElem_inj_iff).mp he
      omega
    · rintro (h | h)
      · subst h; exact hpkmin
      · obtain rfl : i = kmax := by omega
        exact hpkmax
theorem no_out_head [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {P : List V} {e : V} (hPe : P.head? = some e) (hne : ∀ l, P.getLast? = some l → l ≠ e)
    {y0 : V} (hE : ∀ x ∈ appVerts J R, G.Adj e x → x = y0) : ¬ Outcome58 J G R P := by
  rintro ⟨q1, q2, hq1, hq2, H⟩
  rw [hPe] at hq1; cases Option.some_inj.mp hq1
  rcases H with ⟨c1, c2, hc1, -, -, hall1, -, -⟩ |
      ⟨b1, b2, r1, r2, hb, hr1, hr2, hA' | hB | hC | hD⟩
  · exact single_H hJ hR hE c1 hc1 hall1
  · exact single_N hJ hR hE b1 r1 hA'.1
  · exact single_N hJ hR hE b1 r1 hB.1
  · exact hne q2 hq2 hC.1.symm
  · exact single_N hJ hR hE b1 r1 hD.2.1
theorem frame_contra7 [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hJ : IsThreeConn J) (hR : IsAppearance J G R)
    {P : List V} (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) {p1 pn : V}
    (hp1 : P.head? = some p1) (hpn : P.getLast? = some pn) (hp1n : p1 ≠ pn)
    (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hint : ∀ z ∈ P, z ≠ p1 → z ≠ pn → ∀ x ∈ appVerts J R, ¬ G.Adj z x)
    {a1 b1 a2 b2 : W} (h1 : J.Adj a1 b1) (h2 : J.Adj a2 b2) (hb2a1 : b2 ≠ a1) (hb2b1 : b2 ≠ b1)
    (hb1a2 : b1 ≠ a2) (hne : s(a1, b1) ≠ s(a2, b2))
    (hp1A : ∀ x ∈ appVerts J R, G.Adj p1 x → x ∈ R a1 b1)
    (hpnA : ∀ x ∈ appVerts J R, G.Adj pn x → x ∈ R a2 b2)
    (hpnex : ∃ y ∈ R a2 b2, G.Adj pn y)
    (hcase : (∃ x ∈ R a1 b1, ∃ y ∈ R a1 b1, x ≠ y ∧ ¬ G.Adj x y ∧ G.Adj p1 x ∧ G.Adj p1 y) ∨
      (∃ r ∈ R a1 b1, r ∉ appN J R a1 ∧ r ∉ appN J R b1 ∧ G.Adj p1 r ∧
        ∀ x ∈ R a1 b1, G.Adj p1 x → x = r)) : False := by
  classical
  obtain ⟨w, T1, T2, T3, hT1, hT2, hT3, h1w, h2w, h3w, h1e, h2e, h3e, h12', h13', h23', hv2T1,
    hwu, hc2, -, X, hX⟩ := frame_exists (R := R) hJ hR h1 hb2a1 hb2b1 h2.symm hb1a2.symm
  have ip1 : IsInducedPath G (R a1 b1) := rung_ip hR h1
  have nd1 : (R a1 b1).Nodup := ip1.2.1
  have ip2 : IsInducedPath G (R a2 b2) := rung_ip hR h2
  have hT3l : 2 ≤ T3.length := two_le_of_ne h3w h3e hwu
  have hch3 : IsInducedPath G (chain R T3) := chain_ip hR _ hT3 hT3l
  have hXR : ∀ x ∈ X, x ∉ R a2 b2 := by
    intro x hx hx'
    have hnd := hch3.2.1
    rw [hX, List.nodup_append] at hnd
    exact hnd.2.2 x hx x hx' rfl
  have hX3 : ∀ x ∈ X, x ∈ chain R T3 := fun x hx => by rw [hX]; exact List.mem_append_left _ hx
  have d12 : ∀ x ∈ R a1 b1, x ∉ R a2 b2 := fun x hx hx' => hne (same_edge hR h1 h2 hx hx')
  have hb2T1 : b2 ∉ T1 := fun h => hwu (h13' b2 h (mem_of_last h3e)).symm
  have hb2T2 : b2 ∉ T2 := fun h => hwu (h23' b2 h (mem_of_last h3e)).symm
  have hwT1 : w ∈ T1 := mem_of_head h1w
  have hb1T3 : b1 ∉ T3 := fun h => hv2T1 (h23' b1 (mem_of_last h2e) h ▸ hwT1)
  have c1R2 : ∀ x ∈ chain R T1, x ∉ R a2 b2 := chain_noedge hR hT1 h2 (Or.inr hb2T1)
  have c2R2 : ∀ x ∈ chain R T2, x ∉ R a2 b2 := chain_noedge hR hT2 h2 (Or.inr hb2T2)
  have c1R1 : ∀ x ∈ chain R T1, x ∉ R a1 b1 := chain_noedge hR hT1 h1 (Or.inr hv2T1)
  have c3R1 : ∀ x ∈ chain R T3, x ∉ R a1 b1 := chain_noedge hR hT3 h1 (Or.inr hb1T3)
  have hexj : ∃ j, ∃ h : j < (R a2 b2).length, G.Adj pn (R a2 b2)[j] := by
    obtain ⟨y, hy, hpy⟩ := hpnex
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨i, hi, hpy⟩
  obtain ⟨hjL, hpj⟩ := Nat.find_spec hexj
  have hjmin : ∀ i (hi : i < (R a2 b2).length), G.Adj pn (R a2 b2)[i] → Nat.find hexj ≤ i :=
    fun i hi h => Nat.find_min' hexj ⟨hi, h⟩
  generalize Nat.find hexj = j at hjL hpj hjmin
  have hC3eq : (chain R T3).take (X.length + (j + 1)) = X ++ (R a2 b2).take (j + 1) := by
    rw [hX, List.take_append]; simp
  have htakej : ((R a2 b2).take (j + 1)).getLast? = some (R a2 b2)[j] := by
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_take]
    rw [List.getElem?_take, if_pos (by omega)]
    have e : min (j + 1) (R a2 b2).length - 1 = j := by omega
    rw [e, List.getElem?_eq_getElem hjL]
  have hc3l : ((chain R T3).take (X.length + (j + 1))).getLast? = some (R a2 b2)[j] := by
    rw [hC3eq, List.getLast?_append_of_ne_nil]
    · exact htakej
    · intro h; rw [h] at htakej; simp at htakej
  have hpnP : pn = P[P.length - 1]'(by omega) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hpn
    exact (Option.some_inj.mp hpn).symm
  have hp1P : p1 = P[0]'(by omega) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hp1
    exact (Option.some_inj.mp hp1).symm
  have hAv : ∀ {i' j' : ℕ} (x : V), (x ∈ chain R T1 ++ (R a1 b1).take i' ∨
      x ∈ chain R T2 ++ ((R a1 b1).drop j').reverse ∨
      x ∈ (chain R T3).take (X.length + (j + 1))) → x ∈ appVerts J R := by
    intro i' j' x hx
    rcases hx with hx | hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact cf_app hR hT1 x hx
      · exact appVerts_of hR h1 (List.mem_of_mem_take hx)
    · rcases List.mem_append.mp hx with hx | hx
      · exact cf_app hR hT2 x hx
      · exact appVerts_of hR h1 (List.mem_of_mem_drop (List.mem_reverse.mp hx))
    · exact cf_app hR hT3 x (List.mem_of_mem_take hx)
  have pnA : ∀ {i' j' : ℕ} (x : V), (x ∈ chain R T1 ++ (R a1 b1).take i' ∨
      x ∈ chain R T2 ++ ((R a1 b1).drop j').reverse ∨
      x ∈ (chain R T3).take (X.length + (j + 1))) → G.Adj pn x → x = (R a2 b2)[j] := by
    intro i' j' x hx hpx
    have hxR := hpnA x (hAv x hx) hpx
    rcases hx with hx | hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd hxR (c1R2 x hx)
      · exact absurd hxR (d12 x (List.mem_of_mem_take hx))
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd hxR (c2R2 x hx)
      · exact absurd hxR (d12 x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
    · rw [hC3eq] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact absurd hxR (hXR x hx)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take] at hi
        rw [List.getElem_take] at hpx ⊢
        have := hjmin i (by omega) hpx
        have e : i = j := by omega
        subst e; rfl
  rcases hcase with ⟨x, hx, y, hy, hxy, hnxy, hpx, hpy⟩ | ⟨r, hr, hr1, hr2, hpr, huniq⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy
    have main : ∀ a b (ha : a < (R a1 b1).length) (hb : b < (R a1 b1).length), a + 2 ≤ b →
        G.Adj p1 (R a1 b1)[a] → G.Adj p1 (R a1 b1)[b] → False := by
      intro a b ha hb hab hpa hpb
      have hQ : IsInducedPath G P.tail.reverse := by
        rw [← List.drop_one]; exact ip_reverse (ip_drop hP (by omega))
      have hQh : P.tail.reverse.head? = some pn := by
        rw [List.head?_reverse, List.getLast?_tail]
        rw [if_neg (by omega)]
        rw [hpn]
      have hp1Q : p1 ∉ P.tail.reverse := by
        rw [List.mem_reverse]
        rcases P with _ | ⟨q, t⟩
        · simp at hp1
        · simp at hp1; subst hp1; exact (List.nodup_cons.mp hP.2.1).1
      refine frame_link2 hG hR h1 hT1 hT2 hT3 h1w h2w h3w h1e h2e hT3l h12' h13' h23' hv2T1 hc2
        (i' := a + 1) (j' := b) (by omega) (by omega) (by omega) (n3 := X.length + (j + 1))
        (by omega) hc3l hQ hQh
        (fun q hq => hPd q (List.mem_of_mem_tail (List.mem_reverse.mp hq))) ?_ hpj hp1A ?_ ?_ ?_
      · intro q hq x hx hqx
        have hqP : q ∈ P := List.mem_of_mem_tail (List.mem_reverse.mp hq)
        have hq1 : q ≠ p1 := fun h => hp1Q (h ▸ hq)
        by_cases hqn : q = pn
        · subst hqn; exact ⟨rfl, pnA x hx hqx⟩
        · exact absurd hqx (hint q hqP hq1 hqn x (hAv x hx))
      · exact ⟨(R a1 b1)[a], List.mem_append_right _ (mem_take_of_lt ha (by omega)), hpa⟩
      · exact ⟨(R a1 b1)[b], List.mem_append_right _
          (List.mem_reverse.mpr (mem_drop_of_le hb le_rfl)), hpb⟩
      · refine ⟨P[1]'(by omega), List.mem_append_right _ ?_, ?_⟩
        · rw [List.mem_reverse, ← List.drop_one]; exact mem_drop_of_le (by omega) le_rfl
        · rw [hp1P, ip_adj_idx hP (by omega) (by omega)]; omega
    have hab : a ≠ b := fun h => hxy (by subst h; rfl)
    have hnab : ¬ (a + 1 = b ∨ b + 1 = a) := fun h => hnxy ((ip_adj_idx ip1 ha hb).mpr h)
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact main a b ha hb (by omega) hpx hpy
    · exact main b a hb ha (by omega) hpy hpx
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hr1 (headN hR h1 (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk]))
    have hkm : k + 1 ≠ (R a1 b1).length := by
      intro h
      exact hr2 (lastN hR h1 (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; congr 2; omega))
    have hQh : P.reverse.head? = some pn := by rw [List.head?_reverse]; exact hpn
    refine frame_link2 hG hR h1 hT1 hT2 hT3 h1w h2w h3w h1e h2e hT3l h12' h13' h23' hv2T1 hc2
      (i' := k) (j' := k + 1) (by omega) (by omega) (by omega) (n3 := X.length + (j + 1))
      (by omega) hc3l (ip_reverse hP) hQh (fun q hq => hPd q (List.mem_reverse.mp hq)) ?_ hpj
      (v := (R a1 b1)[k]) ?_ ?_ ?_ ?_
    · intro q hq x hx hqx
      have hqP : q ∈ P := List.mem_reverse.mp hq
      by_cases hqn : q = pn
      · subst hqn; exact ⟨rfl, pnA x hx hqx⟩
      by_cases hq1 : q = p1
      · exfalso
        subst hq1
        have hxR := hp1A x (hAv x hx) hqx
        have := huniq x hxR hqx
        subst this
        rcases hx with hx | hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact c1R1 _ hx hxR
          · exact take_drop_disj nd1 le_rfl _ hx (mem_drop_of_le hk le_rfl)
        · rcases List.mem_append.mp hx with hx | hx
          · exact hc2 _ hx hxR
          · exact take_drop_disj nd1 le_rfl _ (mem_take_of_lt hk (by omega)) (List.mem_reverse.mp hx)
        · exact c3R1 _ (List.mem_of_mem_take hx) hxR
      · exact absurd hqx (hint q hqP hq1 hqn x (hAv x hx))
    · intro x hxA hrx
      by_contra hxR
      obtain ⟨c, d, hcd, hxc⟩ := hxA
      have hne' : s(a1, b1) ≠ s(c, d) := by
        intro he
        exact hxR ((mem_edge hR hcd he.symm x).mp hxc)
      obtain ⟨t, ht, -, hrN, -⟩ := adj_cross hR h1 hcd hne' (List.getElem_mem hk) hxc hrx
      rcases ht with rfl | rfl
      · exact hr1 hrN
      · exact hr2 hrN
    · refine ⟨(R a1 b1)[k - 1], List.mem_append_right _ (mem_take_of_lt (by omega) (by omega)), ?_⟩
      rw [ip_adj_idx ip1 hk (by omega)]; omega
    · refine ⟨(R a1 b1)[k + 1], List.mem_append_right _
        (List.mem_reverse.mpr (mem_drop_of_le (by omega) le_rfl)), ?_⟩
      rw [ip_adj_idx ip1 hk (by omega)]; omega
    · exact ⟨p1, List.mem_append_right _ (List.mem_reverse.mpr (mem_of_head hp1)), hpr.symm⟩
end c7b
end SPGT.S58I
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
namespace SPGT.S58I
section c7
theorem orient {W : Type*} {J : SimpleGraph W} {u₁ v₁ u₂ v₂ : W} (hadj₁ : J.Adj u₁ v₁)
    (hadj₂ : J.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ∃ a1 b1 a2 b2, s(a1, b1) = s(u₁, v₁) ∧ s(a2, b2) = s(u₂, v₂) ∧ b2 ≠ a1 ∧ b2 ≠ b1 ∧
      b1 ≠ a2 ∧ b1 ≠ b2 := by
  have n1 := hadj₁.ne
  have n2 := hadj₂.ne
  by_cases e1 : u₁ = u₂
  · subst e1
    have : v₂ ≠ v₁ := by rintro rfl; exact hne rfl
    exact ⟨u₁, v₁, u₁, v₂, rfl, rfl, n2.symm, this, n1.symm, this.symm⟩
  by_cases e2 : u₁ = v₂
  · subst e2
    have : u₂ ≠ v₁ := by rintro rfl; exact hne Sym2.eq_swap
    exact ⟨u₁, v₁, u₁, u₂, rfl, Sym2.eq_swap, n2, this, n1.symm, this.symm⟩
  by_cases e3 : v₁ = u₂
  · subst e3
    have : v₂ ≠ u₁ := by rintro rfl; exact hne Sym2.eq_swap
    exact ⟨v₁, u₁, v₁, v₂, Sym2.eq_swap, rfl, n2.symm, this, n1, this.symm⟩
  by_cases e4 : v₁ = v₂
  · subst e4
    exact ⟨v₁, u₁, v₁, u₂, Sym2.eq_swap, Sym2.eq_swap, n2, Ne.symm e1, n1, e1⟩
  · exact ⟨u₁, v₁, u₂, v₂, rfl, rfl, Ne.symm e2, Ne.symm e4, e3, e4⟩
theorem adj_of_s {W : Type*} {J : SimpleGraph W} {a b u v : W} (h : s(a, b) = s(u, v))
    (huv : J.Adj u v) : J.Adj a b := by
  rcases sym2_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm
theorem claim7 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (u₁ v₁ u₂ v₂ : W) (hadj₁ : J.Adj u₁ v₁) (hadj₂ : J.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appS R u₁ v₁)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appS R u₂ v₂) :
    Outcome58 J G R P := by
  classical
  obtain ⟨a1, b1, a2, b2, e1, e2, hb2a1, hb2b1, hb1a2, hb1b2⟩ := orient hadj₁ hadj₂ hne
  have h1 : J.Adj a1 b1 := adj_of_s e1 hadj₁
  have h2 : J.Adj a2 b2 := adj_of_s e2 hadj₂
  have m1 := mem_edge hR h1 e1
  have m2 := mem_edge hR h2 e2
  have hne' : s(a1, b1) ≠ s(a2, b2) := by rw [e1, e2]; exact hne
  obtain ⟨p1, pn, hp1, hpn, notail, nodl, p1nt, pnnd, p1dl, pntl, p1pn⟩ := path_ends hP hP2
  have hA1 : ∀ z ∈ P.dropLast, ∀ x ∈ appVerts J R, G.Adj z x → x ∈ R a1 b1 :=
    fun z hz x hx h => (m1 x).mpr (h₁ ⟨hx, z, hz, h⟩)
  have hA2 : ∀ z ∈ P.tail, ∀ x ∈ appVerts J R, G.Adj z x → x ∈ R a2 b2 :=
    fun z hz x hx h => (m2 x).mpr (h₂ ⟨hx, z, hz, h⟩)
  have hint : ∀ z ∈ P, z ≠ p1 → z ≠ pn → ∀ x ∈ appVerts J R, ¬ G.Adj z x := by
    intro z hz hz1 hzn x hx hzx
    have hzt : z ∈ P.tail := by by_contra h; exact hz1 (notail z hz h)
    have hzd : z ∈ P.dropLast := by by_contra h; exact hzn (nodl z hz h)
    exact hne' (same_edge hR h1 h2 (hA1 z hzd x hx hzx) (hA2 z hzt x hx hzx))
  have hp1A : ∀ x ∈ appVerts J R, G.Adj p1 x → x ∈ R a1 b1 := hA1 p1 p1dl
  have hpnA : ∀ x ∈ appVerts J R, G.Adj pn x → x ∈ R a2 b2 := hA2 pn pntl
  have hex1 : ∃ x ∈ R a1 b1, G.Adj p1 x := by
    by_contra hcon
    push Not at hcon
    apply hnl; right; refine ⟨u₂, v₂, hadj₂, ?_⟩
    rintro x ⟨hxA, f, hf, hfx⟩
    show x ∈ R u₂ v₂
    by_cases hf1 : f = p1
    · subst hf1; exact absurd hfx (hcon x (hp1A x hxA hfx))
    by_cases hfn : f = pn
    · subst hfn; exact (m2 x).mp (hpnA x hxA hfx)
    · exact absurd hfx (hint f hf hf1 hfn x hxA)
  have hex2 : ∃ y ∈ R a2 b2, G.Adj pn y := by
    by_contra hcon
    push Not at hcon
    apply hnl; right; refine ⟨u₁, v₁, hadj₁, ?_⟩
    rintro x ⟨hxA, f, hf, hfx⟩
    show x ∈ R u₁ v₁
    by_cases hf1 : f = p1
    · subst hf1; exact (m1 x).mp (hp1A x hxA hfx)
    by_cases hfn : f = pn
    · subst hfn; exact absurd hfx (hcon x (hpnA x hxA hfx))
    · exact absurd hfx (hint f hf hf1 hfn x hxA)
  have hPr : IsInducedPath G P.reverse := ip_reverse hP
  have hPr2 : 2 ≤ P.reverse.length := by simpa using hP2
  have hPrd : ∀ z ∈ P.reverse, z ∉ appVerts J R := fun z hz => hPd z (List.mem_reverse.mp hz)
  have hPrm : ∀ z ∈ P.reverse, ¬ IsMajor J G (appS R) (appN J R) z :=
    fun z hz => hnm z (List.mem_reverse.mp hz)
  have hset : {z | z ∈ P.reverse} = {z | z ∈ P} := by ext z; simp
  have hPrl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P.reverse} (appVerts J R)) := by
    rw [hset]; exact hnl
  have hd : {z | z ∈ P.reverse.dropLast} = {z | z ∈ P.tail} := by
    ext z; simp [List.dropLast_reverse]
  have ht : {z | z ∈ P.reverse.tail} = {z | z ∈ P.dropLast} := by
    ext z; simp [List.tail_reverse]
  have hp1r : P.reverse.head? = some pn := by rw [List.head?_reverse]; exact hpn
  have hpnr : P.reverse.getLast? = some p1 := by rw [List.getLast?_reverse]; exact hp1
  have hintr : ∀ z ∈ P.reverse, z ≠ pn → z ≠ p1 → ∀ x ∈ appVerts J R, ¬ G.Adj z x :=
    fun z hz h1' h2' => hint z (List.mem_reverse.mp hz) h2' h1'
  rcases classify hR h1 hex1 with ⟨k1, hk1, hK1⟩ | hc | hc | ⟨c, r, hc, hr, hrN, huniq⟩
  rotate_left
  · exact absurd (frame_contra7 hG hJ hR hP hP2 hp1 hpn p1pn hPd hint h1 h2 hb2a1 hb2b1 hb1a2 hne'
      hp1A hpnA hex2 (Or.inl hc)) id
  · exact absurd (frame_contra7 hG hJ hR hP hP2 hp1 hpn p1pn hPd hint h1 h2 hb2a1 hb2b1 hb1a2 hne'
      hp1A hpnA hex2 (Or.inr hc)) id
  · 
    refine crst_5_8_claim6 G hG J hJ R hR P hP hP2 hPd hnm hnl c a2 b2 h2 ?_ ?_
    · rintro x ⟨hxA, f, hf, hfx⟩
      have hfP : f ∈ P := List.dropLast_subset _ hf
      by_cases hf1 : f = p1
      · subst hf1; rw [huniq x (hp1A x hxA hfx) hfx]; exact hrN
      · have hfn : f ≠ pn := fun h => pnnd (h ▸ hf)
        exact absurd hfx (hint f hfP hf1 hfn x hxA)
    · rintro x ⟨hxA, f, hf, hfx⟩
      show x ∈ R a2 b2
      have hfP : f ∈ P := List.mem_of_mem_tail hf
      by_cases hfn : f = pn
      · subst hfn; exact hpnA x hxA hfx
      · have hf1 : f ≠ p1 := fun h => p1nt (h ▸ hf)
        exact absurd hfx (hint f hfP hf1 hfn x hxA)
  rcases classify hR h2 hex2 with ⟨k2, hk2, hK2⟩ | hc | hc | ⟨c, r, hc, hr, hrN, huniq⟩
  rotate_left
  · exact absurd (frame_contra7 hG hJ hR hPr hPr2 hp1r hpnr p1pn.symm hPrd hintr h2 h1 hb1a2
      hb1b2 hb2a1 (Ne.symm hne') hpnA hp1A hex1 (Or.inl hc)) id
  · exact absurd (frame_contra7 hG hJ hR hPr hPr2 hp1r hpnr p1pn.symm hPrd hintr h2 h1 hb1a2
      hb1b2 hb2a1 (Ne.symm hne') hpnA hp1A hex1 (Or.inr hc)) id
  · 
    exfalso
    have hO := crst_5_8_claim6 G hG J hJ R hR P.reverse hPr hPr2 hPrd hPrm hPrl c a1 b1 h1
      (by
        rw [hd]
        rintro x ⟨hxA, f, hf, hfx⟩
        have hfP : f ∈ P := List.mem_of_mem_tail hf
        by_cases hfn : f = pn
        · subst hfn; rw [huniq x (hpnA x hxA hfx) hfx]; exact hrN
        · have hf1 : f ≠ p1 := fun h => p1nt (h ▸ hf)
          exact absurd hfx (hint f hfP hf1 hfn x hxA))
      (by
        rw [ht]
        rintro x ⟨hxA, f, hf, hfx⟩
        show x ∈ R a1 b1
        have hfP : f ∈ P := List.dropLast_subset _ hf
        by_cases hf1 : f = p1
        · subst hf1; exact hp1A x hxA hfx
        · have hfn : f ≠ pn := fun h => pnnd (h ▸ hf)
          exact absurd hfx (hint f hfP hf1 hfn x hxA))
    refine no_out_head hJ hR hp1r ?_ (y0 := r) (fun x hxA hx => huniq x (hpnA x hxA hx) hx) hO
    intro l hl; rw [hpnr] at hl; cases Option.some_inj.mp hl; exact p1pn
  have hD : ∀ {a b : W} {k : ℕ} (hk : k + 1 < (R a b).length) {e : V}
      (hK : ∀ i (hi : i < (R a b).length), G.Adj e (R a b)[i] ↔ (i = k ∨ i = k + 1)),
      (∀ x ∈ HDelta J R (Sum.inr (a, b, k)), G.Adj e x) ∧
      (∀ x ∈ R a b, G.Adj e x → x ∈ HDelta J R (Sum.inr (a, b, k))) := by
    intro a b k hk e hK
    constructor
    · intro x hx
      change (R a b)[k]? = some x ∨ (R a b)[k + 1]? = some x at hx
      rcases hx with hx | hx
      · rw [List.getElem?_eq_getElem (by omega)] at hx
        cases Option.some_inj.mp hx; exact (hK k (by omega)).mpr (Or.inl rfl)
      · rw [List.getElem?_eq_getElem (by omega)] at hx
        cases Option.some_inj.mp hx; exact (hK (k + 1) (by omega)).mpr (Or.inr rfl)
    · intro x hx hex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      change (R a b)[k]? = some _ ∨ (R a b)[k + 1]? = some _
      rcases (hK i hi).mp hex with rfl | rfl
      · left; exact List.getElem?_eq_getElem _
      · right; exact List.getElem?_eq_getElem _
  obtain ⟨D1a, D1b⟩ := hD hk1 hK1
  obtain ⟨D2a, D2b⟩ := hD hk2 hK2
  refine ⟨p1, pn, hp1, hpn, Or.inl ⟨Sum.inr (a1, b1, k1), Sum.inr (a2, b2, k2), ⟨h1, hk1⟩,
    ⟨h2, hk2⟩, ?_, D1a, D2a, ?_⟩⟩
  · rintro ⟨a', b', -, he1, he2⟩
    change s(a1, b1) = s(a', b') at he1
    change s(a2, b2) = s(a', b') at he2
    exact hne' (he1.trans he2.symm)
  · intro z hz x hxA hzx
    by_cases hz1 : z = p1
    · subst hz1; exact Or.inl ⟨rfl, D1b x (hp1A x hxA hzx) hzx⟩
    by_cases hzn : z = pn
    · subst hzn; exact Or.inr ⟨rfl, D2b x (hpnA x hxA hzx) hzx⟩
    · exact absurd hzx (hint z hz hz1 hzn x hxA)
end c7
end SPGT.S58I
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (u₁ v₁ u₂ v₂ : W) (hadj₁ : J.Adj u₁ v₁) (hadj₂ : J.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appS R u₁ v₁) (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appS R u₂ v₂) :
    Outcome58 J G R P :=
  SPGT.S58I.claim7 G hG J hJ R hR P hP hP2 hPd hnm hnl u₁ v₁ u₂ v₂ hadj₁ hadj₂ hne h₁ h₂
