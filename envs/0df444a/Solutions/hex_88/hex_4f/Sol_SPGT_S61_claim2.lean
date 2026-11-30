-- Prove2me | solution 1 for SPGT.S61.claim2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:46:59.609956+00:00
-- url     : https://prove2.me/submissions/6fe906d1-322f-4582-97fd-2e3ae4684f3d

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_96.hex_c8.Def_SPGT_S61c
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
open StrongPerfectGraph.Main SPGT
namespace SPGT.S61L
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
end SPGT.S61L
open StrongPerfectGraph.Main SPGT
namespace SPGT.S61L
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
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
variable {V : Type*}
theorem berge_compl {G : SimpleGraph V} (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
theorem xone_adj {G : SimpleGraph V} {Q : List V} (hnd : Q.Nodup) {h : V} (hh : h ∈ Xone G Q)
    {a : V} (ha : Q.head? = some a) : ∀ x ∈ Q, (G.Adj h x ↔ x ≠ a) := by
  obtain ⟨hc, hn⟩ := hh
  rcases Q with _ | ⟨b, t⟩
  · simp at ha
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have hbt : b ∉ t := (List.nodup_cons.1 hnd).1
    have hab : ¬ G.Adj h b := by
      intro hb; apply hn
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hc x hx
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hab]
    · exact ⟨fun _ => fun e => hbt (e ▸ hx), fun _ => hc x hx⟩
theorem xtwo_adj {G : SimpleGraph V} {Q : List V} (hnd : Q.Nodup) {h : V} (hh : h ∈ Xtwo G Q)
    {z : V} (hz : Q.getLast? = some z) : ∀ x ∈ Q, (G.Adj h x ↔ x ≠ z) := by
  obtain ⟨hc, hn⟩ := hh
  rcases List.eq_nil_or_concat Q with hQ | ⟨l, w, hQ⟩
  · subst hQ; simp at hz
  · rw [List.concat_eq_append] at hQ
    subst hQ
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hz
    subst hz
    rw [List.dropLast_concat] at hc
    have hwl : w ∉ l := by
      rw [List.nodup_append] at hnd
      intro hm; exact hnd.2.2 w hm w (by simp) rfl
    have hab : ¬ G.Adj h w := by
      intro hb; apply hn
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hc x hx
      · simp at hx; subst hx; exact hb
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨fun _ => fun e => hwl (e ▸ hx), fun _ => hc x hx⟩
    · simp at hx; subst hx; simp [hab]
theorem ycomp_adj {G : SimpleGraph V} {Q : List V} {h : V} (hh : h ∈ Ycomp G Q) :
    ∀ x ∈ Q, G.Adj h x := fun x hx => hh x hx
end SPGT.S61L
namespace SPGT.S61L
variable {V : Type*}
theorem second_adj {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length) :
    Gᶜ.Adj Q[0] Q[1] := by
  have := (hQ.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).2 (Or.inl rfl)
  simpa using this
theorem penult_adj {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length) :
    Gᶜ.Adj Q[Q.length - 2] Q[Q.length - 1] := by
  have := (hQ.2.2 ⟨Q.length - 2, by omega⟩ ⟨Q.length - 1, by omega⟩).2 (Or.inl (by simp; omega))
  simpa using this
theorem xone_notQ {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length)
    {h : V} (hh : h ∈ Xone G Q) : h ∉ Q := by
  intro hm
  have ha : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have e := xone_adj hQ.2.1 hh ha
  have hh0 : h = Q[0] := by
    by_contra hne; exact G.irrefl ((e h hm).2 hne)
  have h01 : Q[1] ≠ Q[0] := fun he => by
    have := (hQ.2.1.getElem_inj_iff).mp he; omega
  have := (e Q[1] (List.getElem_mem _)).2 h01
  rw [hh0] at this
  exact ((SimpleGraph.compl_adj _ _ _).1 (second_adj hQ h2)).2 this
theorem xtwo_notQ {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length)
    {h : V} (hh : h ∈ Xtwo G Q) : h ∉ Q := by
  intro hm
  have hz : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have e := xtwo_adj hQ.2.1 hh hz
  have hh0 : h = Q[Q.length - 1] := by
    by_contra hne; exact G.irrefl ((e h hm).2 hne)
  have h01 : Q[Q.length - 2] ≠ Q[Q.length - 1] := fun he => by
    have := (hQ.2.1.getElem_inj_iff).mp he; omega
  have := (e _ (List.getElem_mem _)).2 h01
  rw [hh0] at this
  exact ((SimpleGraph.compl_adj _ _ _).1 (penult_adj hQ h2)).2 this.symm
theorem ycomp_notQ {G : SimpleGraph V} {Q : List V} {h : V} (hh : h ∈ Ycomp G Q) : h ∉ Q :=
  fun hm => G.irrefl (hh h hm)
theorem xone_ne_ycomp {G : SimpleGraph V} {Q : List V} {h f : V} (hh : h ∈ Xone G Q)
    (hf : f ∈ Ycomp G Q) : h ≠ f := by
  rintro rfl; exact hh.2 hf
theorem xtwo_ne_ycomp {G : SimpleGraph V} {Q : List V} {h f : V} (hh : h ∈ Xtwo G Q)
    (hf : f ∈ Ycomp G Q) : h ≠ f := by
  rintro rfl; exact hh.2 hf
theorem xone_ne_xtwo {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q) (h2 : 2 ≤ Q.length)
    {h k : V} (hh : h ∈ Xone G Q) (hk : k ∈ Xtwo G Q) : h ≠ k := by
  rintro rfl
  apply hh.2
  intro x hx
  have ha : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hz : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  by_cases hx0 : x = Q[0]
  · rw [xtwo_adj hQ.2.1 hk hz x hx]
    intro he; rw [hx0] at he
    have := (hQ.2.1.getElem_inj_iff).mp he; omega
  · exact (xone_adj hQ.2.1 hh ha x hx).2 hx0
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
section gen
variable {W V : Type*}
theorem three_nbrs {J : SimpleGraph W} [Fintype W] [DecidableEq W] (hJ : IsThreeConn J) (c a b : W)
    (ha : a ≠ c) (hb : b ≠ c) : ∃ x, J.Adj c x ∧ x ≠ a ∧ x ≠ b := by
  classical
  let S : Finset W := {a, b}
  have hS : S.card ≤ 2 := Finset.card_le_two
  have hconn := hJ.2 S hS
  have : ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset W) ⊆ {a, b, c} := by
      intro w _
      by_cases h1 : w = a
      · simp [h1]
      · by_cases h2 : w = b
        · simp [h2]
        · simp [hno w h1 h2]
    have := Finset.card_le_card hsub
    have h3 : ({a, b, c} : Finset W).card ≤ 3 := Finset.card_le_three
    have h4 := hJ.1
    rw [Finset.card_univ] at this
    omega
  obtain ⟨w, hwa, hwb, hwc⟩ := this
  have hcS : c ∈ ((↑S : Set W)ᶜ) := by simp [S, ha.symm, hb.symm]
  have hwS : w ∈ ((↑S : Set W)ᶜ) := by simp [S, hwa, hwb]
  obtain ⟨p⟩ := hconn.preconnected ⟨c, hcS⟩ ⟨w, hwS⟩
  cases p with
  | nil => exact (hwc rfl).elim
  | cons h q =>
    rename_i x
    have hx := x.2
    simp only [S, Set.mem_compl_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hx
    exact ⟨x.1, h, hx.1, hx.2⟩
theorem single_of_head_last {l : List V} (hnd : l.Nodup) {z : V} (h1 : l.head? = some z)
    (h2 : l.getLast? = some z) : l = [z] := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h1
  · simp at h1; rw [h1]
  · exfalso
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hm : (a :: b :: t).getLast (by simp) ∈ b :: t := by
      rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
    rw [List.getLast?_eq_getLast (by simp), Option.some.injEq] at h2
    rw [h2] at hm
    exact (List.nodup_cons.1 hnd).1 hm
theorem last_mem_tail {Q : List V} (h2 : 2 ≤ Q.length) {z : V} (hz : Q.getLast? = some z) :
    z ∈ Q.tail := by
  rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.tail_cons]
    rw [List.getLast?_cons_cons] at hz
    exact List.mem_of_getLast? hz
theorem head_mem_dropLast {Q : List V} (h2 : 2 ≤ Q.length) {a : V} (ha : Q.head? = some a) :
    a ∈ Q.dropLast := by
  rcases Q with _ | ⟨a', _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    simp
theorem ycomp_of {G : SimpleGraph V} {Q : List V} (h2 : 2 ≤ Q.length) {f : V}
    (ht : IsCompleteTo G f {y | y ∈ Q.tail}) (hd : IsCompleteTo G f {y | y ∈ Q.dropLast}) :
    f ∈ Ycomp G Q := by
  intro x hx
  rcases Q with _ | ⟨a, t⟩
  · simp at hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hd _ (head_mem_dropLast h2 rfl)
    · exact ht x hx
theorem xtwo_not_tail {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q)
    (h2 : 2 ≤ Q.length) {h : V} (hh : h ∈ Xtwo G Q) : ¬ IsCompleteTo G h {y | y ∈ Q.tail} := by
  intro hc
  have hz : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have e := xtwo_adj hQ.2.1 hh hz
  have hm := last_mem_tail h2 hz
  have := hc _ hm
  rw [e _ (List.mem_of_mem_tail hm)] at this
  exact this rfl
theorem xone_not_dropLast {G : SimpleGraph V} {Q : List V} (hQ : IsInducedPath Gᶜ Q)
    (h2 : 2 ≤ Q.length) {h : V} (hh : h ∈ Xone G Q) :
    ¬ IsCompleteTo G h {y | y ∈ Q.dropLast} := by
  intro hc
  have ha : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have e := xone_adj hQ.2.1 hh ha
  have hm := head_mem_dropLast h2 ha
  have := hc _ hm
  rw [e _ (List.dropLast_subset _ hm)] at this
  exact this rfl
end gen
section app
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem head_ex (hR : IsAppearance J G R) {a b : W} (h : J.Adj a b) :
    ∃ z, (R a b).head? = some z := by
  rcases hl : R a b with _ | ⟨z, t⟩
  · exact absurd hl (rung_ne hR h)
  · exact ⟨z, rfl⟩
theorem heads_ne (hR : IsAppearance J G R) {c a b : W} (ha : J.Adj c a) (hb : J.Adj c b)
    (hab : a ≠ b) {x y : V} (hx : (R c a).head? = some x) (hy : (R c b).head? = some y) :
    x ≠ y := by
  rintro rfl
  rcases sym2_cases (same_edge hR ha hb (mem_of_head hx) (mem_of_head hy)) with ⟨-, h⟩ | ⟨h, -⟩
  · exact hab h
  · exact hb.ne h
theorem sat_use (hR : IsAppearance J G R) {X : Set V} (hs : Saturates J (appS R) (appN J R) X)
    {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w) {x y : V} (hx : (R u v).head? = some x)
    (hy : (R u w).head? = some y) (hxX : x ∉ X) (hyX : y ∉ X) : v = w := by
  apply hs u v w huv huw
  · intro hsub; exact hxX (hsub ⟨headN hR huv hx, mem_of_head hx⟩)
  · intro hsub; exact hyX (hsub ⟨headN hR huw hy, mem_of_head hy⟩)
theorem single_of_N (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {z : V}
    (h1 : (R u v).head? = some z) (h2 : z ∈ appN J R v) : R u v = [z] := by
  have hl := (memN' hR huv (mem_of_head h1)).1 h2
  exact single_of_head_last (rung_ip hR huv).2.1 h1 hl
theorem col_tri (hR : IsAppearance J G R) {u b c : W} (hub : J.Adj u b) (huc : J.Adj u c)
    (hcb : J.Adj c b) (h1 : (R u b).length = 1) (h2 : (R u c).length = 1)
    (h3 : (R c b).length = 1) : False := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have e1 := hcol u b hub
  have e2 := hcol u c huc
  have e3 := hcol c b hcb
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  push_cast at e1 e2 e3
  generalize col u = x at e1 e2 e3
  generalize col b = y at e1 e2 e3
  generalize col c = z at e1 e2 e3
  revert x y z
  decide
theorem far (hR : IsAppearance J G R) {u a b c : W} (hua : J.Adj u a) (hub : J.Adj u b)
    (huc : J.Adj u c) (hca : c ≠ a) (hcb : c ≠ b) {x y f g : V}
    (hx : (R u a).head? = some x) (hy : (R u b).head? = some y) (hf : (R u c).head? = some f)
    (hg : g ∈ appVerts J R) (hgx : ¬ G.Adj x g) (hgy : G.Adj y g) (hxg : x ≠ g) (hfg : f ≠ g) :
    ¬ G.Adj f g := by
  intro hfg'
  obtain ⟨p, q, hpq, hgm⟩ := hg
  have hfm := mem_of_head hf
  have hym := mem_of_head hy
  have hcu : c ≠ u := huc.ne.symm
  have hne_cb : s(u, c) ≠ s(u, b) := by
    intro he; rcases sym2_cases he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hcb h
    · exact hub.ne h
  by_cases hsame : s(u, c) = s(p, q)
  · have hgc : g ∈ R u c := by
      rcases sym2_cases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact hgm
      · subst h1; subst h2; exact (mem_rev hR hpq).2 hgm
    obtain ⟨t, ht1, ht2, hgN, -⟩ := adj_cross hR huc hub hne_cb hgc hym hgy.symm
    have htu : t = u := by
      rcases ht1 with h | h
      · exact h
      · rcases ht2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hcb
    subst htu
    have := (memN hR huc hgc).1 hgN
    rw [hf] at this
    exact hfg (Option.some_inj.1 this)
  · obtain ⟨t, ht1, ht2, hfN, hgN⟩ := adj_cross hR huc hpq hsame hfm hgm hfg'
    rcases ht1 with rfl | rfl
    · exact hgx (adjN hR (headN hR hua hx) hgN hxg)
    · obtain ⟨s, hts, hs⟩ := hgN
      have hgs := mem_of_head hs
      have hsu : s ≠ u := by
        rintro rfl
        apply hsame
        have := same_edge hR hpq hts hgm hgs
        rw [this]; exact Sym2.eq_swap
      have hne2 : s(t, s) ≠ s(u, b) := by
        intro he; rcases sym2_cases he with ⟨h, -⟩ | ⟨h, -⟩
        · exact hcu h
        · exact hcb h
      obtain ⟨t', ht1', ht2', hgN', hyN'⟩ := adj_cross hR hts hub hne2 hgs hym hgy.symm
      have ht'b : t' = b := by
        rcases ht2' with h | h
        · subst h; rcases ht1' with h' | h'
          · exact absurd h'.symm hcu
          · exact absurd h'.symm hsu
        · exact h
      subst ht'b
      have hsb : s = t' := by
        rcases ht1' with h | h
        · exact absurd h.symm hcb
        · exact h.symm
      subst hsb
      have e1 := single_of_N hR hub hy hyN'
      have e2 := single_of_N hR huc hf hfN
      have e3 := single_of_N hR hts hs hgN'
      exact col_tri hR hub huc hts (by rw [e1]; rfl) (by rw [e2]; rfl) (by rw [e3]; rfl)
end app
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
theorem third_ycomp {W V : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
    {R : W → W → List V} {Q : List V} (hS : Setting G J R Q) {u a b c : W}
    (hua : J.Adj u a) (hub : J.Adj u b) (huc : J.Adj u c) (hca : c ≠ a) (hcb : c ≠ b)
    {h₁ h₂ f : V} (hh1 : (R u a).head? = some h₁) (hh2 : (R u b).head? = some h₂)
    (hf : (R u c).head? = some f) (h1X : h₁ ∈ Xone G Q) (h2X : h₂ ∈ Xtwo G Q) :
    f ∈ Ycomp G Q := by
  obtain ⟨-, -, hR, hQ, hQ2, -, -, hs1, hs2⟩ := hS
  apply ycomp_of hQ2
  · by_contra hn
    exact hcb (sat_use hR hs1 huc hub hf hh2 hn (xtwo_not_tail hQ hQ2 h2X))
  · by_contra hn
    exact hca (sat_use hR hs2 huc hua hf hh1 hn (xone_not_dropLast hQ hQ2 h1X))
theorem claim2_proof {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (u : W) (h₁ h₂ h₃ h₄ : V) (h1u : h₁ ∈ appN J R u) (h2u : h₂ ∈ appN J R u)
    (h1X : h₁ ∈ Xone G Q) (h2X : h₂ ∈ Xtwo G Q) (h3 : h₃ ∈ appVerts J R) (h4 : h₄ ∈ appVerts J R)
    (h3X : h₃ ∈ Ycomp G Q) (h4X : h₄ ∈ Ycomp G Q) (a23 : G.Adj h₂ h₃) (a34 : G.Adj h₃ h₄)
    (a41 : G.Adj h₄ h₁) (n13 : ¬ G.Adj h₁ h₃) (n24 : ¬ G.Adj h₂ h₄) : False := by
  have hS' := hS
  obtain ⟨hG, hJ, hR, hQ, hQ2, -⟩ := hS
  obtain ⟨a, hua, hh1⟩ := h1u
  obtain ⟨b, hub, hh2⟩ := h2u
  have h12 : h₁ ≠ h₂ := xone_ne_xtwo hQ hQ2 h1X h2X
  have hab : a ≠ b := by
    rintro rfl; rw [hh1] at hh2; exact h12 (Option.some_inj.1 hh2)
  obtain ⟨c, huc, hca, hcb⟩ := three_nbrs hJ u a b hua.ne.symm hub.ne.symm
  obtain ⟨f, hf⟩ := head_ex hR huc
  have hfX : f ∈ Ycomp G Q := third_ycomp hS' hua hub huc hca hcb hh1 hh2 hf h1X h2X
  have N1 := headN hR hua hh1
  have N2 := headN hR hub hh2
  have Nf := headN hR huc hf
  have f1 : f ≠ h₁ := (xone_ne_ycomp h1X hfX).symm
  have f2 : f ≠ h₂ := (xtwo_ne_ycomp h2X hfX).symm
  have af1 : G.Adj f h₁ := adjN hR Nf N1 f1
  have af2 : G.Adj f h₂ := adjN hR Nf N2 f2
  have a12 : G.Adj h₁ h₂ := adjN hR N1 N2 h12
  have f3 : f ≠ h₃ := by rintro rfl; exact n13 af1.symm
  have f4 : f ≠ h₄ := by rintro rfl; exact n24 af2.symm
  have n13' : h₁ ≠ h₃ := xone_ne_ycomp h1X h3X
  have n24' : h₂ ≠ h₄ := xtwo_ne_ycomp h2X h4X
  have n23 : h₂ ≠ h₃ := xtwo_ne_ycomp h2X h3X
  have n14 : h₁ ≠ h₄ := xone_ne_ycomp h1X h4X
  have n34 : h₃ ≠ h₄ := G.ne_of_adj a34
  have nf3 : ¬ G.Adj f h₃ := far hR hua hub huc hca hcb hh1 hh2 hf h3 n13 a23 n13' f3
  have nf4 : ¬ G.Adj f h₄ := far hR hub hua huc hcb hca hh2 hh1 hf h4 n24 a41.symm n24' f4
  have hq : IsInducedPath Gᶜ [h₂, h₄, f, h₃, h₁] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨n24', f2.symm, n23, h12.symm⟩, ⟨f4.symm, n34.symm, n14.symm⟩, ⟨f3, f1⟩, n13'.symm⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [SimpleGraph.compl_adj, f1, f2, f3, f4, h12, n13', n24', n23, n14, n34,
          f1.symm, f2.symm, f3.symm, f4.symm, h12.symm, n13'.symm, n24'.symm, n23.symm, n14.symm,
          n34.symm, af1, af2, a12, a23, a34, a41, af1.symm, af2.symm, a12.symm, a23.symm,
          a34.symm, a41.symm, n13, n24, nf3, nf4, G.adj_comm h₃ f, G.adj_comm h₄ f,
          G.adj_comm h₃ h₁, G.adj_comm h₄ h₂]
  have ha : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hz : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have e1 := xone_adj hQ.2.1 h1X ha
  have e2 := xtwo_adj hQ.2.1 h2X hz
  have hd : ∀ x ∈ Q, x ∉ [h₂, h₄, f, h₃, h₁] := by
    intro x hx hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact xtwo_notQ hQ hQ2 h2X hx
    · exact ycomp_notQ h4X hx
    · exact ycomp_notQ hfX hx
    · exact ycomp_notQ h3X hx
    · exact xone_notQ hQ hQ2 h1X hx
  have hc : ∀ x ∈ Q, ∀ y ∈ [h₂, h₄, f, h₃, h₁], Gᶜ.Adj x y ↔
      (Q.getLast? = some x ∧ [h₂, h₄, f, h₃, h₁].head? = some y) ∨
        (Q.head? = some x ∧ [h₂, h₄, f, h₃, h₁].getLast? = some y) := by
    intro x hx y hy
    have hxy : x ≠ y := fun e => hd x hx (e ▸ hy)
    rw [SimpleGraph.compl_adj, ha, hz]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq]
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · rw [G.adj_comm, e2 x hx]
      constructor
      · rintro ⟨-, h⟩; left; exact ⟨(not_not.1 h).symm, rfl⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact ⟨hxy, not_not.2 h.symm⟩
        · exact absurd h h12
    · rw [G.adj_comm]
      simp only [h4X x hx, not_true_eq_false, and_false, false_iff, not_or, not_and]
      exact ⟨fun _ h => n24' h, fun _ h => n14 h⟩
    · rw [G.adj_comm]
      simp only [hfX x hx, not_true_eq_false, and_false, false_iff, not_or, not_and]
      exact ⟨fun _ h => f2 h.symm, fun _ h => f1 h.symm⟩
    · rw [G.adj_comm]
      simp only [h3X x hx, not_true_eq_false, and_false, false_iff, not_or, not_and]
      exact ⟨fun _ h => n23 h, fun _ h => n13' h⟩
    · rw [G.adj_comm, e1 x hx]
      constructor
      · rintro ⟨-, h⟩; right; exact ⟨(not_not.1 h).symm, rfl⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h.symm h12
        · exact ⟨hxy, not_not.2 h.symm⟩
  have hev := hole_even (berge_compl hG) hQ hq hd hc (by simp)
  simp only [List.length_cons, List.length_nil] at hev
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := hev
  omega
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (u : W) (h₁ h₂ h₃ h₄ : V) (h1u : h₁ ∈ appN J R u) (h2u : h₂ ∈ appN J R u)
    (h1X : h₁ ∈ Xone G Q) (h2X : h₂ ∈ Xtwo G Q) (h3 : h₃ ∈ appVerts J R) (h4 : h₄ ∈ appVerts J R)
    (h3X : h₃ ∈ Ycomp G Q) (h4X : h₄ ∈ Ycomp G Q) (a23 : G.Adj h₂ h₃) (a34 : G.Adj h₃ h₄)
    (a41 : G.Adj h₄ h₁) (n13 : ¬ G.Adj h₁ h₃) (n24 : ¬ G.Adj h₂ h₄) : False :=
  SPGT.S61L.claim2_proof G J R Q hS hodd u h₁ h₂ h₃ h₄ h1u h2u h1X h2X h3 h4 h3X h4X a23 a34 a41 n13 n24
