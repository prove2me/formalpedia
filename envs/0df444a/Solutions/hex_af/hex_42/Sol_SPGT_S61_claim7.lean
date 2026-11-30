-- Prove2me | solution 1 for SPGT.S61.claim7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:06.65087+00:00
-- url     : https://prove2.me/submissions/048277f3-c56f-457c-80d1-ce9d9c4dd55d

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
import Theorems.hex_8b.hex_e4.Thm_SPGT_Tools_lemma_2_1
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
section gen
variable {W V : Type*}
theorem conn_of_ip {G : SimpleGraph V} {f : List V} (hf : IsInducedPath G f) :
    IsConnectedSet G {v | v ∈ f} := by
  have hpos : 0 < f.length := List.length_pos_iff.mpr hf.1
  have hstep : ∀ i (hi : i < f.length),
      (G.induce {v | v ∈ f}).Reachable ⟨f[0], List.getElem_mem _⟩ ⟨f[i], List.getElem_mem _⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj f[k] f[k + 1]
      have := (hf.2.2 ⟨k, by omega⟩ ⟨k + 1, hi⟩).mpr (Or.inl rfl)
      simpa using this
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (hstep i hi).symm.trans (hstep j hj)
theorem conn_pair {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    IsConnectedSet Gᶜ ({x, y} : Set V) := by
  have hc : Gᶜ.Adj x y := (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, hn⟩
  have key : (Gᶜ.induce ({x, y} : Set V)).Reachable ⟨x, by simp⟩ ⟨y, by simp⟩ :=
    SimpleGraph.Adj.reachable (by simpa using hc)
  intro u hu v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact key
  · exact key.symm
  · rfl
theorem k4_adj {J : SimpleGraph W} (hK : IsK4Graph J) (u v : W) : J.Adj u v ↔ u ≠ v := by
  obtain ⟨e⟩ := hK
  rw [← e.map_adj_iff]
  simp
theorem k4_all [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hK : IsK4Graph J) {w₁ w₂ w₃ w₄ : W}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄)
    (h34 : w₃ ≠ w₄) (u : W) : u = w₁ ∨ u = w₂ ∨ u = w₃ ∨ u = w₄ := by
  obtain ⟨e⟩ := hK
  have hc : Fintype.card W = 4 := by rw [Fintype.card_congr e.toEquiv]; simp
  have hs : ({w₁, w₂, w₃, w₄} : Finset W).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  have hu : ({w₁, w₂, w₃, w₄} : Finset W) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hs, hc])
  have : u ∈ ({w₁, w₂, w₃, w₄} : Finset W) := by rw [hu]; exact Finset.mem_univ u
  simpa using this
theorem sne {a b c d : W} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases h1 with h | h
    · exact h e1
    · exact h e2
  · rcases h2 with h | h
    · exact h e1
    · exact h e2
end gen
section app
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem ne_of_rungs (hR : IsAppearance J G R) {a b c d : W} (h1 : J.Adj a b) (h2 : J.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {x y : V} (hx : x ∈ R a b) (hy : y ∈ R c d) : x ≠ y := by
  rintro rfl
  exact hR.2.1 a b c d h1 h2 hne x hx hy
theorem notQ_of_app [Fintype W] {Q : List V} (hS : Setting G J R Q) {x : V}
    (hx : x ∈ appVerts J R) : x ∉ Q := by
  intro hm
  exact (hS.2.2.2.2.2.1 x hm).1 hx
theorem xedge [Fintype W] [DecidableEq W] {Q : List V} (hS : Setting G J R Q) (u : W) :
    ∃ v e, J.Adj u v ∧ (R u v).head? = some e ∧ e ∈ Ycomp G Q := by
  obtain ⟨-, hJ, hR, hQ, hQ2, -, -, hs1, hs2⟩ := hS
  obtain ⟨w, hw⟩ := (by
    by_contra hno
    push Not at hno
    have := hJ.1
    have h1 : (Finset.univ : Finset W) ⊆ {u} := by intro x _; simp [hno x]
    have := Finset.card_le_card h1
    rw [Finset.card_univ, Finset.card_singleton] at this
    omega : ∃ w, w ≠ u)
  obtain ⟨v1, h1, -, -⟩ := three_nbrs hJ u w w hw hw
  obtain ⟨v2, h2, h21, -⟩ := three_nbrs hJ u v1 v1 h1.ne.symm h1.ne.symm
  obtain ⟨v3, h3, h31, h32⟩ := three_nbrs hJ u v1 v2 h1.ne.symm h2.ne.symm
  obtain ⟨e1, he1⟩ := head_ex hR h1
  obtain ⟨e2, he2⟩ := head_ex hR h2
  obtain ⟨e3, he3⟩ := head_ex hR h3
  by_contra hno
  push Not at hno
  have n1 := hno v1 e1 h1 he1
  have n2 := hno v2 e2 h2 he2
  have n3 := hno v3 e3 h3 he3
  have s1 : ∀ {x y : W} {ex ey : V}, J.Adj u x → J.Adj u y → (R u x).head? = some ex →
      (R u y).head? = some ey → x ≠ y →
      ¬ (¬ IsCompleteTo G ex {z | z ∈ Q.tail} ∧ ¬ IsCompleteTo G ey {z | z ∈ Q.tail}) :=
    fun hx hy hex hey hxy h => hxy (sat_use hR hs1 hx hy hex hey h.1 h.2)
  have s2 : ∀ {x y : W} {ex ey : V}, J.Adj u x → J.Adj u y → (R u x).head? = some ex →
      (R u y).head? = some ey → x ≠ y →
      ¬ (¬ IsCompleteTo G ex {z | z ∈ Q.dropLast} ∧ ¬ IsCompleteTo G ey {z | z ∈ Q.dropLast}) :=
    fun hx hy hex hey hxy h => hxy (sat_use hR hs2 hx hy hex hey h.1 h.2)
  have y1 : ¬ (IsCompleteTo G e1 {z | z ∈ Q.tail} ∧ IsCompleteTo G e1 {z | z ∈ Q.dropLast}) :=
    fun h => n1 (ycomp_of hQ2 h.1 h.2)
  have y2 : ¬ (IsCompleteTo G e2 {z | z ∈ Q.tail} ∧ IsCompleteTo G e2 {z | z ∈ Q.dropLast}) :=
    fun h => n2 (ycomp_of hQ2 h.1 h.2)
  have y3 : ¬ (IsCompleteTo G e3 {z | z ∈ Q.tail} ∧ IsCompleteTo G e3 {z | z ∈ Q.dropLast}) :=
    fun h => n3 (ycomp_of hQ2 h.1 h.2)
  have a12 := s1 h1 h2 he1 he2 h21.symm
  have a13 := s1 h1 h3 he1 he3 h31.symm
  have a23 := s1 h2 h3 he2 he3 h32.symm
  have b12 := s2 h1 h2 he1 he2 h21.symm
  have b13 := s2 h1 h3 he1 he3 h31.symm
  have b23 := s2 h2 h3 he2 he3 h32.symm
  by_cases p1 : IsCompleteTo G e1 {z | z ∈ Q.tail} <;> by_cases q1 : IsCompleteTo G e1 {z | z ∈ Q.dropLast} <;> by_cases p2 : IsCompleteTo G e2 {z | z ∈ Q.tail} <;> by_cases q2 : IsCompleteTo G e2 {z | z ∈ Q.dropLast} <;> by_cases p3 : IsCompleteTo G e3 {z | z ∈ Q.tail} <;> by_cases q3 : IsCompleteTo G e3 {z | z ∈ Q.dropLast} <;>
    first
    | exact y1 ⟨p1, q1⟩ | exact y2 ⟨p2, q2⟩ | exact y3 ⟨p3, q3⟩
    | exact a12 ⟨p1, p2⟩ | exact a13 ⟨p1, p3⟩ | exact a23 ⟨p2, p3⟩
    | exact b12 ⟨q1, q2⟩ | exact b13 ⟨q1, q3⟩ | exact b23 ⟨q2, q3⟩
end app
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
section gen
variable {V : Type*}
theorem get_ext {L : List V} {e1 e2 u : V} {i : ℕ} (h : (e1 :: (L ++ [e2]))[i]? = some u) :
    (i = 0 ∧ u = e1) ∨ (∃ j, i = j + 1 ∧ j < L.length ∧ L[j]? = some u) ∨
      (i = L.length + 1 ∧ u = e2) := by
  rcases i with _ | j
  · left; simp at h; exact ⟨rfl, h.symm⟩
  · simp only [List.getElem?_cons_succ] at h
    by_cases hj : j < L.length
    · right; left
      rw [List.getElem?_append_left hj] at h
      exact ⟨j, rfl, hj, h⟩
    · right; right
      rw [List.getElem?_append_right (by omega)] at h
      have : j - L.length = 0 := by
        by_contra hne
        rw [List.getElem?_singleton] at h
        simp [hne] at h
      simp [this] at h
      exact ⟨by omega, h.symm⟩
theorem ext_pos {L : List V} {e1 e2 : V} {j : ℕ} (hj : j < L.length) :
    (e1 :: (L ++ [e2]))[j + 1]? = some L[j] := by
  simp [List.getElem?_append_left hj]
theorem ext_head {L : List V} {e1 e2 : V} : (e1 :: (L ++ [e2])).head? = some e1 := rfl
theorem ext_last {L : List V} {e1 e2 : V} : (e1 :: (L ++ [e2])).getLast? = some e2 := by
  rw [← List.cons_append, List.getLast?_append]; simp
theorem no_complete_edge {G : SimpleGraph V} {X : Set V} {L : List V} {e1 e2 : V} (hne : L ≠ [])
    (hL : ∀ z ∈ L, ¬ IsCompleteTo G z X) : ¬ HasCompleteEdge G X (e1 :: (L ++ [e2])) := by
  rintro ⟨i, u, w, hu, hw, cu, cw⟩
  rcases get_ext hu with ⟨rfl, rfl⟩ | ⟨j, rfl, hj, hj'⟩ | ⟨rfl, rfl⟩
  · have hpos : 0 < L.length := List.length_pos_iff.mpr hne
    have := ext_pos (e1 := u) (e2 := e2) hpos
    rw [this] at hw
    cases hw
    exact hL _ (List.getElem_mem _) cw
  · exact hL u (List.mem_of_getElem? hj') cu
  · rw [List.getElem?_eq_none (by simp)] at hw; cases hw
theorem leap_info {G : SimpleGraph V} {L : List V} {e1 e2 α β : V} (hL : L.Nodup)
    (h2 : 2 ≤ L.length) (hleap : SPGT.IsLeap G (e1 :: (L ++ [e2])) α β) :
    α ≠ β ∧ ¬ G.Adj α β ∧ (∀ z ∈ L, G.Adj α z ↔ L.head? = some z) ∧
      (∀ z ∈ L, G.Adj β z ↔ L.getLast? = some z) := by
  obtain ⟨hn, ha, hb⟩ := hleap
  have hlen : (e1 :: (L ++ [e2])).length = L.length + 2 := by simp
  refine ⟨?_, hn, ?_, ?_⟩
  · rintro rfl
    have p1 := ext_pos (e1 := e1) (e2 := e2) (show 0 < L.length by omega)
    have x1 := (ha 1 _ p1).2 (Or.inr (Or.inl rfl))
    have x2 := (hb 1 _ p1).1 x1
    rw [hlen] at x2
    omega
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [ha (j + 1) _ (ext_pos hj), hlen, head_iff hL hj]
    omega
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    rw [hb (j + 1) _ (ext_pos hj), hlen, last_iff hL hj]
    omega
theorem antipath_case {G : SimpleGraph V} {q s β α : V} {Q3 : List V}
    (hQ3 : SPGT.IsPathVia Gᶜ Q3 q s {β, α}) (hodd : Odd (Q3.length - 1)) (hqs : G.Adj q s)
    (hsβ : ¬ G.Adj s β) : G.Adj q β := by
  obtain ⟨hip, hh, hl, hint⟩ := hQ3
  have hnd := hip.2.1
  have hI : ∀ i (hi : i < Q3.length), 0 < i → i + 1 < Q3.length → Q3[i] = β ∨ Q3[i] = α := by
    intro i hi h0 h1
    have : Q3[i] ∈ SPGT.Interior Q3 := ⟨i, h0, h1, by simp [hi]⟩
    simpa using hint this
  have adj : ∀ i j (hi : i < Q3.length) (hj : j < Q3.length),
      Gᶜ.Adj Q3[i] Q3[j] ↔ (i + 1 = j ∨ j + 1 = i) := fun i j hi hj =>
    hip.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  rcases Q3 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, t⟩⟩⟩⟩⟩
  · simp at hh
  · simp at hh hl; subst hh; subst hl
    exact absurd hqs (G.irrefl)
  · simp at hh hl; subst hh; subst hl
    have := (adj 0 1 (by simp) (by simp)).2 (Or.inl rfl)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
    exact absurd hqs ((SimpleGraph.compl_adj _ _ _).1 this).2
  · simp only [List.length_cons, List.length_nil] at hodd; exact absurd hodd (by decide)
  · simp at hh hl; subst hh; subst hl
    have i1 := hI 1 (by simp) (by omega) (by simp)
    have i2 := hI 2 (by simp) (by omega) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at i1 i2
    have n13 := (adj 1 3 (by simp) (by simp))
    have n02 := (adj 0 2 (by simp) (by simp))
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, SimpleGraph.compl_adj] at n13 n02
    have d13 : x1 ≠ x3 := by intro h; subst h; simp at hnd
    have d02 : x0 ≠ x2 := by intro h; subst h; simp at hnd
    have d12 : x1 ≠ x2 := by intro h; subst h; simp at hnd
    have a13 : G.Adj x1 x3 := by
      by_contra h; have := n13.1 ⟨d13, h⟩; omega
    have a02 : G.Adj x0 x2 := by
      by_contra h; have := n02.1 ⟨d02, h⟩; omega
    rcases i1 with rfl | rfl
    · exact absurd a13.symm hsβ
    · rcases i2 with rfl | rfl
      · exact a02
      · exact absurd rfl d12
  · exfalso
    have i1 := hI 1 (by simp) (by omega) (by simp)
    have i2 := hI 2 (by simp) (by omega) (by simp)
    have i3 := hI 3 (by simp) (by omega) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at i1 i2 i3
    have h12 : x1 ≠ x2 := by intro h; subst h; simp at hnd
    have h13 : x1 ≠ x3 := by intro h; subst h; simp at hnd
    have h23 : x2 ≠ x3 := by intro h; subst h; simp at hnd
    rcases i1 with rfl | rfl <;> rcases i2 with rfl | rfl <;> rcases i3 with h | h <;>
      first | exact h12 rfl | exact h13 h.symm | exact h23 h.symm | skip
    all_goals (subst h; first | exact h12 rfl | exact h13 rfl | exact h23 rfl)
end gen
section app
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem ext_path (hR : IsAppearance J G R) {u v x y : W} (huv : J.Adj u v) (hux : J.Adj u x)
    (hvy : J.Adj v y) (hxv : x ≠ v) (hyu : y ≠ u) (hxy : x ≠ y) {e1 e2 : V}
    (he1 : R u x = [e1]) (he2 : R v y = [e2]) : IsInducedPath G (e1 :: (R u v ++ [e2])) := by
  have m1 : e1 ∈ R u x := by rw [he1]; simp
  have m2 : e2 ∈ R v y := by rw [he2]; simp
  have h1 : (R u x).head? = some e1 := by rw [he1]; rfl
  have h2 : (R v y).head? = some e2 := by rw [he2]; rfl
  have hne : R u v ≠ [] := rung_ne hR huv
  have e2n : e2 ∉ R u v := by
    intro hm
    exact ne_of_rungs hR hvy huv (sne (Or.inl huv.ne.symm) (Or.inr hyu)) m2 hm rfl
  have ip1 : IsInducedPath G (R u v ++ [e2]) := by
    refine ip_append_single (rung_ip hR huv) e2n ?_
    intro z hz
    have hz' : z ∈ R v u := (mem_rev hR huv).2 hz
    rw [(hR.2.2.2.1 v u y huv.symm hvy hyu.symm z hz' e2 m2), h2, rev hR huv,
      List.head?_reverse]
    simp
  refine ip_cons ip1 ?_ ?_
  · intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact ne_of_rungs hR hux huv (sne (Or.inr hxv) (Or.inl huv.ne)) m1 hm rfl
    · simp at hm
      exact ne_of_rungs hR hux hvy (sne (Or.inl huv.ne) (Or.inl hyu.symm)) m1 (hm ▸ m2) rfl
  · intro z hz
    have hhd : (R u v ++ [e2]).head? = (R u v).head? := by
      rcases hl : R u v with _ | ⟨w, t⟩
      · exact absurd hl hne
      · rfl
    rw [hhd]
    rcases List.mem_append.1 hz with hz | hz
    · rw [hR.2.2.2.1 u x v hux huv hxv e1 m1 z hz, h1]
      simp
    · simp only [List.mem_singleton] at hz; rw [hz]
      have : ¬ G.Adj e1 e2 := nadj_disj hR hux hvy huv.ne hyu.symm hxv hxy m1 m2
      simp only [this, false_iff]
      intro h
      exact e2n (mem_of_head h)
theorem rung6 (hR : IsAppearance J G R) {w₁ w₂ w₃ w₄ : W}
    (hall : ∀ u, u = w₁ ∨ u = w₂ ∨ u = w₃ ∨ u = w₄) {ea eb ec ed : V}
    (ha : R w₁ w₂ = [ea]) (hb : R w₂ w₃ = [eb]) (hc : R w₃ w₄ = [ec]) (hd : R w₄ w₁ = [ed])
    {x : V} (hx : x ∈ appVerts J R) :
    x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x ∈ R w₂ w₄ ∨ x ∈ R w₃ w₁ := by
  obtain ⟨u, v, huv, hm⟩ := hx
  rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd huv (J.irrefl)
    | (rw [ha] at hm; simp at hm; tauto)
    | (rw [hb] at hm; simp at hm; tauto)
    | (rw [hc] at hm; simp at hm; tauto)
    | (rw [hd] at hm; simp at hm; tauto)
    | (rw [rev hR huv.symm, ha] at hm; simp at hm; tauto)
    | (rw [rev hR huv.symm, hb] at hm; simp at hm; tauto)
    | (rw [rev hR huv.symm, hc] at hm; simp at hm; tauto)
    | (rw [rev hR huv.symm, hd] at hm; simp at hm; tauto)
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((mem_rev hR huv.symm).1 hm)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mem_rev hR huv.symm).1 hm)))))
end app
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
theorem par_diag {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {w₁ w₂ w₃ : W} (j12 : J.Adj w₁ w₂) (j23 : J.Adj w₂ w₃)
    (j13 : J.Adj w₁ w₃) (h1 : (R w₁ w₂).length = 1) (h2 : (R w₂ w₃).length = 1) :
    Even (R w₁ w₃).length := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have e1 := hcol _ _ j12
  have e2 := hcol _ _ j23
  have e3 := hcol _ _ j13
  rw [h1] at e1; rw [h2] at e2
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← e3]
  push_cast at e1 e2
  revert e1 e2
  generalize col w₁ = x; generalize col w₂ = y; generalize col w₃ = z
  revert x y z; decide
theorem core_long {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : SimpleGraph W} {R : W → W → List V} {Q : List V}
    (hS : Setting G J R Q) (hK : IsK4Graph J) {w₁ w₂ w₃ w₄ : W}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄)
    (h34 : w₃ ≠ w₄) {ea eb ec ed : V} (ha : R w₁ w₂ = [ea]) (hb : R w₂ w₃ = [eb])
    (hc : R w₃ w₄ = [ec]) (hd : R w₄ w₁ = [ed])
    (hX : ∀ x ∈ appVerts J R, x ∈ Ycomp G Q → x = ea ∨ x = eb ∨ x = ec ∨ x = ed)
    (haX : ea ∉ Ycomp G Q) (hP : 4 ≤ (R w₂ w₄).length) : Out45 G J R {y | y ∈ Q} := by
  have hS' := hS
  obtain ⟨hG, hJ, hR, hQ, hQ2, hmaj, -, hs1, hs2⟩ := hS
  have hA := k4_adj hK
  have hall := k4_all hK h12 h13 h14 h23 h24 h34
  have j12 : J.Adj w₁ w₂ := (hA _ _).2 h12
  have j21 : J.Adj w₂ w₁ := j12.symm
  have j23 : J.Adj w₂ w₃ := (hA _ _).2 h23
  have j32 : J.Adj w₃ w₂ := j23.symm
  have j34 : J.Adj w₃ w₄ := (hA _ _).2 h34
  have j14 : J.Adj w₁ w₄ := (hA _ _).2 h14
  have j41 : J.Adj w₄ w₁ := j14.symm
  have j24 : J.Adj w₂ w₄ := (hA _ _).2 h24
  have j42 : J.Adj w₄ w₂ := j24.symm
  have j13 : J.Adj w₁ w₃ := (hA _ _).2 h13
  have j31 : J.Adj w₃ w₁ := j13.symm
  have ma : ea ∈ R w₁ w₂ := by rw [ha]; simp
  have mb : eb ∈ R w₂ w₃ := by rw [hb]; simp
  have mc : ec ∈ R w₃ w₄ := by rw [hc]; simp
  have md : ed ∈ R w₄ w₁ := by rw [hd]; simp
  have ha' : R w₂ w₁ = [ea] := by rw [rev hR j12, ha]; rfl
  have hb' : R w₃ w₂ = [eb] := by rw [rev hR j23, hb]; rfl
  have hd' : R w₁ w₄ = [ed] := by rw [rev hR j41, hd]; rfl
  obtain ⟨p, hp⟩ := head_ex hR j24
  obtain ⟨r, hr⟩ := head_ex hR j42
  obtain ⟨q, hq⟩ := head_ex hR j31
  obtain ⟨s, hs⟩ := head_ex hR j13
  have hrl : (R w₂ w₄).getLast? = some r := by rw [← List.head?_reverse, ← rev hR j24]; exact hr
  have hsl : (R w₃ w₁).getLast? = some s := by rw [← List.head?_reverse, ← rev hR j31]; exact hs
  have mp : p ∈ R w₂ w₄ := mem_of_head hp
  have mr : r ∈ R w₂ w₄ := mem_of_last hrl
  have mq : q ∈ R w₃ w₁ := mem_of_head hq
  have ms : s ∈ R w₃ w₁ := mem_of_last hsl
  have sPa : s(w₂, w₄) ≠ s(w₁, w₂) := sne (Or.inl h12.symm) (Or.inr h14.symm)
  have sPb : s(w₂, w₄) ≠ s(w₂, w₃) := sne (Or.inr h34.symm) (Or.inl h23)
  have sPc : s(w₂, w₄) ≠ s(w₃, w₄) := sne (Or.inl h23) (Or.inl h24)
  have sPd : s(w₂, w₄) ≠ s(w₄, w₁) := sne (Or.inl h24) (Or.inl h12.symm)
  have sPM : s(w₂, w₄) ≠ s(w₃, w₁) := sne (Or.inl h23) (Or.inl h12.symm)
  have sMa : s(w₃, w₁) ≠ s(w₁, w₂) := sne (Or.inl h13.symm) (Or.inl h23.symm)
  have sMb : s(w₃, w₁) ≠ s(w₂, w₃) := sne (Or.inl h23.symm) (Or.inr h12)
  have sMc : s(w₃, w₁) ≠ s(w₃, w₄) := sne (Or.inr h14) (Or.inl h34)
  have sMd : s(w₃, w₁) ≠ s(w₄, w₁) := sne (Or.inl h34) (Or.inl h13.symm)
  have PnY : ∀ x ∈ R w₂ w₄, x ∉ Ycomp G Q := by
    intro x hx hY
    rcases hX x (appVerts_of hR j24 hx) hY with rfl | rfl | rfl | rfl
    · exact ne_of_rungs hR j24 j12 sPa hx ma rfl
    · exact ne_of_rungs hR j24 j23 sPb hx mb rfl
    · exact ne_of_rungs hR j24 j34 sPc hx mc rfl
    · exact ne_of_rungs hR j24 j41 sPd hx md rfl
  have MnY : ∀ x ∈ R w₃ w₁, x ∉ Ycomp G Q := by
    intro x hx hY
    rcases hX x (appVerts_of hR j31 hx) hY with rfl | rfl | rfl | rfl
    · exact ne_of_rungs hR j31 j12 sMa hx ma rfl
    · exact ne_of_rungs hR j31 j23 sMb hx mb rfl
    · exact ne_of_rungs hR j31 j34 sMc hx mc rfl
    · exact ne_of_rungs hR j31 j41 sMd hx md rfl
  have ebX : eb ∈ Ycomp G Q := by
    obtain ⟨v, e, hv, he, heY⟩ := xedge hS' w₂
    rcases hall v with rfl | rfl | rfl | rfl
    · rw [ha'] at he; simp only [List.head?_cons, Option.some.injEq] at he; subst he
      exact absurd heY haX
    · exact absurd hv (J.irrefl)
    · rw [hb] at he; simp only [List.head?_cons, Option.some.injEq] at he; subst he; exact heY
    · exact absurd heY (PnY e (mem_of_head he))
  have edX : ed ∈ Ycomp G Q := by
    obtain ⟨v, e, hv, he, heY⟩ := xedge hS' w₁
    rcases hall v with rfl | rfl | rfl | rfl
    · exact absurd hv (J.irrefl)
    · rw [ha] at he; simp only [List.head?_cons, Option.some.injEq] at he; subst he
      exact absurd heY haX
    · exact absurd heY (MnY e ((mem_rev hR j13).2 (mem_of_head he)))
    · rw [hd'] at he; simp only [List.head?_cons, Option.some.injEq] at he; subst he; exact heY
  have haw2 : (R w₂ w₁).head? = some ea := by rw [ha']; rfl
  have haw1 : (R w₁ w₂).head? = some ea := by rw [ha]; rfl
  have hcw3 : (R w₃ w₄).head? = some ec := by rw [hc]; rfl
  have hy0 : ∃ y0 ∈ Q, (∀ y ∈ Q, G.Adj p y ↔ y ≠ y0) ∧ (∀ y ∈ Q, G.Adj s y ↔ y ≠ y0) := by
    have pnY := PnY p mp
    have snY := MnY s ms
    by_cases hT : IsCompleteTo G ea {z | z ∈ Q.tail}
    · have hT2 : ¬ IsCompleteTo G ea {z | z ∈ Q.dropLast} := fun h => haX (ycomp_of hQ2 hT h)
      have pT : IsCompleteTo G p {z | z ∈ Q.dropLast} := by
        by_contra h; exact h14 (sat_use hR hs2 j21 j24 haw2 hp hT2 h)
      have sT : IsCompleteTo G s {z | z ∈ Q.dropLast} := by
        by_contra h; exact h23 (sat_use hR hs2 j12 j13 haw1 hs hT2 h)
      have hz : Q.getLast? = some Q[Q.length - 1] := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
      exact ⟨_, List.getElem_mem _, xtwo_adj hQ.2.1 ⟨pT, pnY⟩ hz, xtwo_adj hQ.2.1 ⟨sT, snY⟩ hz⟩
    · have pT : IsCompleteTo G p {z | z ∈ Q.tail} := by
        by_contra h; exact h14 (sat_use hR hs1 j21 j24 haw2 hp hT h)
      have sT : IsCompleteTo G s {z | z ∈ Q.tail} := by
        by_contra h; exact h23 (sat_use hR hs1 j12 j13 haw1 hs hT h)
      have ha0 : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
      exact ⟨_, List.getElem_mem _, xone_adj hQ.2.1 ⟨pT, pnY⟩ ha0, xone_adj hQ.2.1 ⟨sT, snY⟩ ha0⟩
  obtain ⟨y0, -, hpy0, hsy0⟩ := hy0
  have hPnd := (rung_ip hR j24).2.1
  have hMnd := (rung_ip hR j31).2.1
  have hevP : Even (R w₂ w₄).length :=
    par_diag hR j23 j34 j24 (by rw [hb]; rfl) (by rw [hc]; rfl)
  have hevM : Even (R w₃ w₁).length :=
    par_diag hR j34 j41 j31 (by rw [hc]; rfl) (by rw [hd]; rfl)
  have hM2 : 2 ≤ (R w₃ w₁).length := by
    have := List.length_pos_iff.mpr (rung_ne hR j31)
    obtain ⟨k, hk⟩ := hevM; omega
  have hP' : IsInducedPath G (eb :: (R w₂ w₄ ++ [ed])) :=
    ext_path hR j24 j23 j41 h34 h12 h13.symm hb hd
  have appQ : ∀ {u v : W} {x : V}, J.Adj u v → x ∈ R u v → x ∉ Q :=
    fun huv hx => notQ_of_app hS' (appVerts_of hR huv hx)
  rcases SPGT.Tools.lemma_2_1 G hG {y | y ∈ Q} (conn_of_ip hQ) _ hP' (by
      intro v hv
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hv | rfl
      · exact appQ j23 mb
      · exact appQ j24 hv
      · exact appQ j41 md) (by
      simp only [List.length_cons, List.length_append, List.length_nil]
      obtain ⟨k, hk⟩ := hevP; exact ⟨k, by omega⟩) eb ed ext_head ext_last ebX edX
    with h1 | ⟨-, α, hα, β, hβ, hleap⟩ | ⟨hlen, -⟩
  · exact absurd h1 (no_complete_edge (rung_ne hR j24) PnY)
  rotate_left
  · simp at hlen; omega
  have hα' : α ∈ Q := hα
  have hβ' : β ∈ Q := hβ
  obtain ⟨hαβ, nαβ, Pα, Pβ⟩ := leap_info hPnd (by omega) hleap
  have αp : G.Adj α p := (Pα p mp).2 hp
  have βr : G.Adj β r := (Pβ r mr).2 hrl
  have βp : ¬ G.Adj β p := by
    intro h
    have hl := (Pβ p mp).1 h
    have := single_of_head_last hPnd hp hl
    rw [this] at hP; simp at hP
  have βy0 : β = y0 := by
    by_contra hne; exact βp ((hpy0 β hβ').2 hne).symm
  have αs : G.Adj α s := ((hsy0 α hα').2 (by rw [← βy0]; exact hαβ)).symm
  have βs : ¬ G.Adj β s := fun h => ((hsy0 β hβ').1 h.symm) βy0
  have nocommon : ∀ z ∈ R w₃ w₁, ¬ (G.Adj β z ∧ G.Adj α z) := by
    rintro z hz ⟨bz, az⟩
    have hβz : β ≠ z := fun h => appQ j31 hz (h ▸ hβ')
    have hαz : α ≠ z := fun h => appQ j31 hz (h ▸ hα')
    have hq3 : IsInducedPath G [β, z, α] := by
      refine ⟨by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hβz, hαβ.symm⟩, hαz.symm⟩
      · intro i j
        fin_cases i <;> fin_cases j <;>
          simp [bz, az, az.symm, nαβ, G.adj_comm β α, G.adj_comm z β]
    have hd3 : ∀ x ∈ R w₂ w₄, x ∉ [β, z, α] := by
      intro x hx hm
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact appQ j24 hx hβ'
      · exact ne_of_rungs hR j24 j31 sPM hx hz rfl
      · exact appQ j24 hx hα'
    have hc3 : ∀ x ∈ R w₂ w₄, ∀ y ∈ [β, z, α], G.Adj x y ↔
        ((R w₂ w₄).getLast? = some x ∧ [β, z, α].head? = some y) ∨
          ((R w₂ w₄).head? = some x ∧ [β, z, α].getLast? = some y) := by
      intro x hx y hy
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq]
      rcases hy with rfl | rfl | rfl
      · rw [G.adj_comm, Pβ x hx]; simp [hαβ]
      · have : ¬ G.Adj x y :=
          nadj_disj hR j24 j31 h23 h12.symm h34.symm h14.symm hx hz
        simp [this, hβz, hαz]
      · rw [G.adj_comm, Pα x hx]; simp [hαβ.symm]
    have hev := hole_even hG (rung_ip hR j24) hq3 hd3 hc3 (by simp; omega)
    simp only [List.length_cons, List.length_nil] at hev
    obtain ⟨k, hk⟩ := hevP
    obtain ⟨m, hm⟩ := hev
    omega
  have hP'' : IsInducedPath G (eb :: (R w₃ w₁ ++ [ed])) :=
    ext_path hR j31 j32 j14 h12.symm h34.symm h24 hb' hd'
  have hM : (∀ z ∈ R w₃ w₁, G.Adj β z ↔ (R w₃ w₁).head? = some z) ∧
      (∀ z ∈ R w₃ w₁, G.Adj α z ↔ (R w₃ w₁).getLast? = some z) := by
    rcases SPGT.Tools.lemma_2_1 G hG ({β, α} : Set V) (conn_pair hαβ.symm (fun h => nαβ h.symm))
        _ hP'' (by
        intro v hv hvX
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvX
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
        have hvQ : v ∈ Q := by rcases hvX with rfl | rfl <;> assumption
        rcases hv with rfl | hv | rfl
        · exact appQ j23 mb hvQ
        · exact appQ j31 hv hvQ
        · exact appQ j41 md hvQ) (by
        simp only [List.length_cons, List.length_append, List.length_nil]
        obtain ⟨k, hk⟩ := hevM; exact ⟨k, by omega⟩) eb ed ext_head ext_last (by
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl
        · exact ebX _ hβ'
        · exact ebX _ hα') (by
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl
        · exact edX _ hβ'
        · exact edX _ hα')
      with h1 | ⟨-, α', hα'', β', hβ'', hleap2⟩ | ⟨hlen, Q3, x, y, hx1, hy2, hpv, hodd3⟩
    · exfalso
      refine no_complete_edge (rung_ne hR j31) ?_ h1
      intro z hz hcomp
      exact nocommon z hz ⟨(hcomp β (by simp)).symm, (hcomp α (by simp)).symm⟩
    · obtain ⟨hαβ', -, Mα, Mβ⟩ := leap_info hMnd hM2 hleap2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα'' hβ''
      have hβ'α : β' = α := by
        rcases hβ'' with rfl | h
        · exact absurd ((Mβ s ms).2 hsl) βs
        · exact h
      subst hβ'α
      have hα'β : α' = β := by
        rcases hα'' with h | h
        · exact h
        · exact absurd h hαβ'
      subst hα'β
      exact ⟨Mα, Mβ⟩
    · simp only [List.length_cons, List.length_append, List.length_singleton] at hlen
      obtain ⟨q', s', hqs⟩ : ∃ q' s', R w₃ w₁ = [q', s'] := by
        rcases h : R w₃ w₁ with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, t⟩⟩⟩
        · rw [h] at hlen; simp at hlen
        · rw [h] at hlen; simp at hlen
        · exact ⟨u1, u2, rfl⟩
        · rw [h] at hlen; simp at hlen
      rw [hqs] at hq hsl hx1 hy2 hMnd
      simp only [List.head?_cons, Option.some.injEq] at hq
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hsl
      subst q'; subst s'
      simp only [List.cons_append, List.singleton_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hx1 hy2
      subst x; subst y
      have hqs' : G.Adj q s := by
        have hip := rung_ip hR j31
        rw [hqs] at hip
        have := hip.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩
        simpa using this
      have βq := antipath_case hpv hodd3 hqs' (fun h => βs h.symm)
      have nq : q ≠ s := by intro h; simp [h] at hMnd
      rw [hqs]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · simp [βq.symm]
        · simp [βs, nq]
      · intro z hz
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · have : ¬ G.Adj α z := fun h => nocommon z (by rw [hqs]; simp) ⟨βq.symm, h⟩
          simp [this, nq.symm]
        · simp [αs]
  obtain ⟨Mβ, Mα⟩ := hM
  have βq : G.Adj β q := (Mβ q mq).2 hq
  have αq : ¬ G.Adj α q := fun h => nocommon q mq ⟨βq, h⟩
  have αc : G.Adj α ec := by
    by_contra h; exact h14 (sat_use hR (hmaj α hα').2 j31 j34 hq hcw3 αq h)
  have βa : G.Adj β ea := by
    by_contra h; exact h23.symm (sat_use hR (hmaj β hβ').2 j13 j12 hs haw1 βs h)
  right
  refine ⟨hK, Or.inl ⟨hK, w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, by rw [ha]; rfl,
    by rw [hb]; rfl, by rw [hc]; rfl, by rw [hd]; rfl⟩, w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24,
    h34, ea, eb, ec, ed, p, q, r, s, ha, hb, hc, hd, hp, hq, hr, hs, β, hβ, α, hα, hαβ.symm,
    (fun h => nαβ h.symm), βa, (ebX β hβ').symm, (edX β hβ').symm, βq, βr, ?_,
    (ebX α hα').symm, αc, (edX α hα').symm, αp, αs, ?_⟩
  · intro x hx hxa
    rcases rung6 hR hall ha hb hc hd hx with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have := (Pβ x h).1 hxa; rw [hrl] at this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Option.some_inj.1 this).symm))))
    · have := (Mβ x h).1 hxa; rw [hq] at this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Option.some_inj.1 this).symm))))
  · intro x hx hxa
    rcases rung6 hR hall ha hb hc hd hx with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have := (Pα x h).1 hxa; rw [hp] at this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Option.some_inj.1 this).symm))))
    · have := (Mα x h).1 hxa; rw [hsl] at this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Option.some_inj.1 this).symm))))
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
theorem ncard8 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : SimpleGraph W} {R : W → W → List V}
    (hR : IsAppearance J G R) (hK : IsK4Graph J) {w₁ w₂ w₃ w₄ : W}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄)
    (h34 : w₃ ≠ w₄) {ea eb ec ed : V} (ha : R w₁ w₂ = [ea]) (hb : R w₂ w₃ = [eb])
    (hc : R w₃ w₄ = [ec]) (hd : R w₄ w₁ = [ed]) {p r s q : V} (hPe : R w₂ w₄ = [p, r])
    (hMe : R w₁ w₃ = [s, q]) : (appVerts J R).ncard = 8 := by
  have hA := k4_adj hK
  have hall := k4_all hK h12 h13 h14 h23 h24 h34
  have j12 : J.Adj w₁ w₂ := (hA _ _).2 h12
  have j23 : J.Adj w₂ w₃ := (hA _ _).2 h23
  have j34 : J.Adj w₃ w₄ := (hA _ _).2 h34
  have j41 : J.Adj w₄ w₁ := ((hA _ _).2 h14).symm
  have j24 : J.Adj w₂ w₄ := (hA _ _).2 h24
  have j13 : J.Adj w₁ w₃ := (hA _ _).2 h13
  have ma : ea ∈ R w₁ w₂ := by rw [ha]; simp
  have mb : eb ∈ R w₂ w₃ := by rw [hb]; simp
  have mc : ec ∈ R w₃ w₄ := by rw [hc]; simp
  have md : ed ∈ R w₄ w₁ := by rw [hd]; simp
  have mp : p ∈ R w₂ w₄ := by rw [hPe]; simp
  have mr : r ∈ R w₂ w₄ := by rw [hPe]; simp
  have ms : s ∈ R w₁ w₃ := by rw [hMe]; simp
  have mq : q ∈ R w₁ w₃ := by rw [hMe]; simp
  have n_ea_eb : ea ≠ eb := ne_of_rungs hR j12 j23 (sne (Or.inl h12) (Or.inl h13)) ma mb
  have n_ea_ec : ea ≠ ec := ne_of_rungs hR j12 j34 (sne (Or.inl h13) (Or.inl h14)) ma mc
  have n_ea_ed : ea ≠ ed := ne_of_rungs hR j12 j41 (sne (Or.inl h14) (Or.inr h24)) ma md
  have n_ea_p : ea ≠ p := ne_of_rungs hR j12 j24 (sne (Or.inl h12) (Or.inl h14)) ma mp
  have n_ea_r : ea ≠ r := ne_of_rungs hR j12 j24 (sne (Or.inl h12) (Or.inl h14)) ma mr
  have n_ea_s : ea ≠ s := ne_of_rungs hR j12 j13 (sne (Or.inr h23) (Or.inl h13)) ma ms
  have n_ea_q : ea ≠ q := ne_of_rungs hR j12 j13 (sne (Or.inr h23) (Or.inl h13)) ma mq
  have n_eb_ec : eb ≠ ec := ne_of_rungs hR j23 j34 (sne (Or.inl h23) (Or.inl h24)) mb mc
  have n_eb_ed : eb ≠ ed := ne_of_rungs hR j23 j41 (sne (Or.inl h24) (Or.inl h12.symm)) mb md
  have n_eb_p : eb ≠ p := ne_of_rungs hR j23 j24 (sne (Or.inr h34) (Or.inl h24)) mb mp
  have n_eb_r : eb ≠ r := ne_of_rungs hR j23 j24 (sne (Or.inr h34) (Or.inl h24)) mb mr
  have n_eb_s : eb ≠ s := ne_of_rungs hR j23 j13 (sne (Or.inl h12.symm) (Or.inl h23)) mb ms
  have n_eb_q : eb ≠ q := ne_of_rungs hR j23 j13 (sne (Or.inl h12.symm) (Or.inl h23)) mb mq
  have n_ec_ed : ec ≠ ed := ne_of_rungs hR j34 j41 (sne (Or.inl h34) (Or.inl h13.symm)) mc md
  have n_ec_p : ec ≠ p := ne_of_rungs hR j34 j24 (sne (Or.inl h23.symm) (Or.inl h34)) mc mp
  have n_ec_r : ec ≠ r := ne_of_rungs hR j34 j24 (sne (Or.inl h23.symm) (Or.inl h34)) mc mr
  have n_ec_s : ec ≠ s := ne_of_rungs hR j34 j13 (sne (Or.inl h13.symm) (Or.inr h14.symm)) mc ms
  have n_ec_q : ec ≠ q := ne_of_rungs hR j34 j13 (sne (Or.inl h13.symm) (Or.inr h14.symm)) mc mq
  have n_ed_p : ed ≠ p := ne_of_rungs hR j41 j24 (sne (Or.inl h24.symm) (Or.inr h12)) md mp
  have n_ed_r : ed ≠ r := ne_of_rungs hR j41 j24 (sne (Or.inl h24.symm) (Or.inr h12)) md mr
  have n_ed_s : ed ≠ s := ne_of_rungs hR j41 j13 (sne (Or.inl h14.symm) (Or.inl h34.symm)) md ms
  have n_ed_q : ed ≠ q := ne_of_rungs hR j41 j13 (sne (Or.inl h14.symm) (Or.inl h34.symm)) md mq
  have n_p_s : p ≠ s := ne_of_rungs hR j24 j13 (sne (Or.inl h12.symm) (Or.inl h23)) mp ms
  have n_p_q : p ≠ q := ne_of_rungs hR j24 j13 (sne (Or.inl h12.symm) (Or.inl h23)) mp mq
  have n_r_s : r ≠ s := ne_of_rungs hR j24 j13 (sne (Or.inl h12.symm) (Or.inl h23)) mr ms
  have n_r_q : r ≠ q := ne_of_rungs hR j24 j13 (sne (Or.inl h12.symm) (Or.inl h23)) mr mq
  have n_p_r : p ≠ r := by
    intro h; have := (rung_ip hR j24).2.1; rw [hPe, h] at this; simp at this
  have n_s_q : s ≠ q := by
    intro h; have := (rung_ip hR j13).2.1; rw [hMe, h] at this; simp at this
  have hset : appVerts J R = {x | x ∈ [ea, eb, ec, ed, p, r, s, q]} := by
    ext x
    constructor
    · intro hx
      rcases rung6 hR hall ha hb hc hd hx with h | h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · rw [hPe] at h; simp at h; rcases h with h | h <;> simp [h]
      · rw [mem_rev hR j13, hMe] at h; simp at h; rcases h with h | h <;> simp [h]
    · intro hx
      simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact appVerts_of hR j12 ma
      · exact appVerts_of hR j23 mb
      · exact appVerts_of hR j34 mc
      · exact appVerts_of hR j41 md
      · exact appVerts_of hR j24 mp
      · exact appVerts_of hR j24 mr
      · exact appVerts_of hR j13 ms
      · exact appVerts_of hR j13 mq
  have hnd : [ea, eb, ec, ed, p, r, s, q].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    constructorm* _ ∧ _
    all_goals first | assumption | trivial | simp
  have : {x | x ∈ [ea, eb, ec, ed, p, r, s, q]} = (([ea, eb, ec, ed, p, r, s, q].toFinset : Finset V) : Set V) := by
    ext; simp
  rw [hset, this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  rfl
theorem core {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {J : SimpleGraph W} {R : W → W → List V} {Q : List V}
    (hS : Setting G J R Q) (hK : IsK4Graph J) {w₁ w₂ w₃ w₄ : W}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄)
    (h34 : w₃ ≠ w₄) {ea eb ec ed : V} (ha : R w₁ w₂ = [ea]) (hb : R w₂ w₃ = [eb])
    (hc : R w₃ w₄ = [ec]) (hd : R w₄ w₁ = [ed])
    (hX : ∀ x ∈ appVerts J R, x ∈ Ycomp G Q → x = ea ∨ x = eb ∨ x = ec ∨ x = ed)
    (haX : ea ∉ Ycomp G Q) : Out45 G J R {y | y ∈ Q} := by
  have hR := hS.2.2.1
  have hA := k4_adj hK
  have j12 : J.Adj w₁ w₂ := (hA _ _).2 h12
  have j23 : J.Adj w₂ w₃ := (hA _ _).2 h23
  have j34 : J.Adj w₃ w₄ := (hA _ _).2 h34
  have j14 : J.Adj w₁ w₄ := (hA _ _).2 h14
  have j24 : J.Adj w₂ w₄ := (hA _ _).2 h24
  have j13 : J.Adj w₁ w₃ := (hA _ _).2 h13
  have ha' : R w₂ w₁ = [ea] := by rw [rev hR j12, ha]; rfl
  have hb' : R w₃ w₂ = [eb] := by rw [rev hR j23, hb]; rfl
  have hc' : R w₄ w₃ = [ec] := by rw [rev hR j34, hc]; rfl
  have hd' : R w₁ w₄ = [ed] := by rw [rev hR j14.symm, hd]; rfl
  by_cases hP : 4 ≤ (R w₂ w₄).length
  · exact core_long hS hK h12 h13 h14 h23 h24 h34 ha hb hc hd hX haX hP
  by_cases hM : 4 ≤ (R w₁ w₃).length
  · refine core_long hS hK h12.symm h24 h23 h14 h13 h34.symm ha' hd' hc' hb' ?_ haX hM
    intro x hx hy
    have := hX x hx hy
    tauto
  left
  refine ⟨hK, ?_⟩
  have eP : Even (R w₂ w₄).length := par_diag hR j23 j34 j24 (by rw [hb]; rfl) (by rw [hc]; rfl)
  have eM : Even (R w₁ w₃).length := par_diag hR j12 j23 j13 (by rw [ha]; rfl) (by rw [hb]; rfl)
  have pP := List.length_pos_iff.mpr (rung_ne hR j24)
  have pM := List.length_pos_iff.mpr (rung_ne hR j13)
  have l2 : ∀ (L : List V), Even L.length → 0 < L.length → ¬ 4 ≤ L.length → ∃ x y, L = [x, y] := by
    intro L he hp h4
    obtain ⟨k, hk⟩ := he
    rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
    · simp at hp
    · simp at hk; omega
    · exact ⟨x, y, rfl⟩
    · simp only [List.length_cons] at hk h4; omega
  obtain ⟨p, r, hPe⟩ := l2 _ eP pP hP
  obtain ⟨s, q, hMe⟩ := l2 _ eM pM hM
  exact ncard8 hR hK h12 h13 h14 h23 h24 h34 ha hb hc hd hPe hMe
theorem claim1c_proof {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hC : Config1 G J R Q) : Out45 G J R {y | y ∈ Q} := by
  obtain ⟨hK, w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, ea, eb, ec, ed, ha, hb, hc, hd, hX,
    hnot⟩ := hC
  by_cases A : ea ∈ Ycomp G Q
  · by_cases B : eb ∈ Ycomp G Q
    · by_cases C : ec ∈ Ycomp G Q
      · by_cases D : ed ∈ Ycomp G Q
        · exact absurd ⟨A, B, C, D⟩ hnot
        · refine core hS hK h14.symm h24.symm h34.symm h12 h13 h23 hd ha hb hc ?_ D
          intro x hx hy; have := hX x hx hy; tauto
      · refine core hS hK h34 h13.symm h23.symm h14.symm h24.symm h12 hc hd ha hb ?_ C
        intro x hx hy; have := hX x hx hy; tauto
    · refine core hS hK h23 h24 h12.symm h34 h13.symm h14.symm hb hc hd ha ?_ B
      intro x hx hy; have := hX x hx hy; tauto
  · exact core hS hK h12 h13 h14 h23 h24 h34 ha hb hc hd hX A
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
def hd {W V : Type*} [Inhabited V] (R : W → W → List V) (u v : W) : V := (R u v).headI
section H
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} [Inhabited V]
theorem hd_head (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R u v).head? = some (hd R u v) := by
  unfold hd
  rcases hl : R u v with _ | ⟨z, t⟩
  · exact absurd hl (rung_ne hR h)
  · rfl
theorem hd_mem (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : hd R u v ∈ R u v :=
  mem_of_head (hd_head hR h)
theorem hd_N (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : hd R u v ∈ appN J R u :=
  headN hR h (hd_head hR h)
theorem hd_app (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : hd R u v ∈ appVerts J R :=
  appVerts_of hR h (hd_mem hR h)
theorem hd_last (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R u v).getLast? = some (hd R v u) := by
  rw [← List.head?_reverse, ← rev hR h]; exact hd_head hR h.symm
theorem hd_ne (hR : IsAppearance J G R) {u v w : W} (hv : J.Adj u v) (hw : J.Adj u w)
    (hvw : v ≠ w) : hd R u v ≠ hd R u w :=
  heads_ne hR hv hw hvw (hd_head hR hv) (hd_head hR hw)
theorem hd_adj (hR : IsAppearance J G R) {u v w : W} (hv : J.Adj u v) (hw : J.Adj u w)
    (hvw : v ≠ w) : G.Adj (hd R u v) (hd R u w) :=
  adjN hR (hd_N hR hv) (hd_N hR hw) (hd_ne hR hv hw hvw)
theorem len_symm (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R v u).length = (R u v).length := by rw [rev hR h, List.length_reverse]
theorem single_R (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) (hs : (R u v).length = 1) :
    R u v = [hd R u v] := by
  have h1 := hd_head hR h
  rcases hl : R u v with _ | ⟨z, _ | ⟨z', t⟩⟩
  · simp [hl] at hs
  · rw [hl] at h1; simp at h1; rw [h1]
  · simp [hl] at hs
theorem single_eq (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) (hs : (R u v).length = 1) :
    hd R u v = hd R v u := by
  have h2 := hd_last hR h
  rw [single_R hR h hs] at h2
  simpa using h2
theorem single_N (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) (hs : (R u v).length = 1) :
    hd R u v ∈ appN J R v := by
  rw [single_eq hR h hs]; exact hd_N hR h.symm
theorem len_two (hR : IsAppearance J G R) {u x : W} (h : J.Adj u x)
    (ha : G.Adj (hd R u x) (hd R x u)) : (R u x).length = 2 := by
  have hip := rung_ip hR h
  have hpos : 0 < (R u x).length := List.length_pos_iff.mpr (rung_ne hR h)
  have e0 : (R u x)[0] = hd R u x := by
    have := hd_head hR h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at this
    exact Option.some_inj.1 this
  have eL : (R u x)[(R u x).length - 1] = hd R x u := by
    have := hd_last hR h
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some_inj.1 this
  have key := hip.2.2 ⟨0, hpos⟩ ⟨(R u x).length - 1, by omega⟩
  simp only [List.get_eq_getElem] at key
  rw [e0, eL] at key
  have := key.1 ha
  simp at this
  omega
theorem meet (hR : IsAppearance J G R) {u x w y : W} (hux : J.Adj u x) (hwy : J.Adj w y)
    (h : G.Adj (hd R u x) (hd R w y)) :
    u = w ∨ (u = y ∧ (R w y).length = 1) ∨ (x = w ∧ (R u x).length = 1) ∨
      (x = y ∧ (R u x).length = 1 ∧ (R w y).length = 1) ∨
      (u = y ∧ x = w ∧ (R u x).length = 2) := by
  by_cases hs : s(u, x) = s(w, y)
  · rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · subst e1; subst e2; exact absurd h (G.irrefl)
    · subst e1; subst e2
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, len_two hR hux h⟩)))
  · obtain ⟨t, h1, h2, hN1, hN2⟩ := adj_cross hR hux hwy hs (hd_mem hR hux) (hd_mem hR hwy) h
    have s1 : t = x → (R u x).length = 1 := by
      intro e; rw [e] at hN1
      rw [single_of_N hR hux (hd_head hR hux) hN1]; rfl
    have s2 : t = y → (R w y).length = 1 := by
      intro e; rw [e] at hN2
      rw [single_of_N hR hwy (hd_head hR hwy) hN2]; rfl
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact Or.inl (e1.symm.trans e2)
    · exact Or.inr (Or.inl ⟨e1.symm.trans e2, s2 e2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e1.symm.trans e2, s1 e1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1.symm.trans e2, s1 e1, s2 e2⟩)))
theorem par3 (hR : IsAppearance J G R) {a b c : W} (hab : J.Adj a b) (hbc : J.Adj b c)
    (hac : J.Adj a c) : Even ((R a b).length + (R b c).length + (R a c).length) := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  apply ZMod.natCast_eq_zero_iff_even.mp
  push_cast
  rw [← hcol _ _ hab, ← hcol _ _ hbc, ← hcol _ _ hac]
  generalize col a = x; generalize col b = y; generalize col c = z
  revert x y z; decide
theorem tri_single (hR : IsAppearance J G R) {a b c : W} (hab : J.Adj a b) (hbc : J.Adj b c)
    (hac : J.Adj a c) (h1 : (R a b).length = 1) (h2 : (R b c).length = 1)
    (h3 : (R a c).length = 1) : False := by
  have := par3 hR hab hbc hac
  rw [h1, h2, h3] at this
  exact absurd this (by decide)
theorem all_in_closed {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W}
    (hJ : IsThreeConn J) {S : Finset W} (hS : S.card ≤ 2) {C : Set W} {b : W} (hb : b ∈ C)
    (hbS : b ∉ S) (hC : ∀ x ∈ C, x ∉ S → ∀ y, J.Adj x y → y ∉ S → y ∈ C) :
    ∀ w, w ∉ S → w ∈ C := by
  intro w hw
  obtain ⟨p⟩ := (hJ.2 S hS).preconnected ⟨b, by simpa using hbS⟩ ⟨w, by simpa using hw⟩
  suffices key : ∀ (x y : ((↑S : Set W)ᶜ : Set W)) (q : (J.induce ((↑S : Set W)ᶜ)).Walk x y),
      x.1 ∈ C → y.1 ∈ C from key _ _ p hb
  intro x y q
  induction q with
  | nil => exact id
  | cons h q ih =>
    rename_i a z c
    intro ha
    apply ih
    have hz := z.2
    have hax := a.2
    simp only [Set.mem_compl_iff, Finset.mem_coe] at hz hax
    exact hC _ ha hax _ h hz
theorem card4 {W : Type*} [Fintype W] [DecidableEq W] {w₁ w₂ w₃ w₄ : W}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄) (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄)
    (h34 : w₃ ≠ w₄) (hall : ∀ u, u = w₁ ∨ u = w₂ ∨ u = w₃ ∨ u = w₄) : Fintype.card W = 4 := by
  have hs : ({w₁, w₂, w₃, w₄} : Finset W).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hu : ({w₁, w₂, w₃, w₄} : Finset W) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro u; rcases hall u with rfl | rfl | rfl | rfl <;> simp
  rw [← Finset.card_univ, ← hu, hs]
theorem k4_of {W : Type*} [Fintype W] {J : SimpleGraph W} (hJ : ∀ a b, J.Adj a b ↔ a ≠ b)
    (hc : Fintype.card W = 4) : IsK4Graph J := by
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  show (⊤ : SimpleGraph (Fin 4)).Adj (e a) (e b) ↔ J.Adj a b
  rw [SimpleGraph.top_adj, hJ]
  exact e.injective.ne_iff
theorem k33_of {W : Type*} {J : SimpleGraph W} (φ : Fin 3 ⊕ Fin 3 → W)
    (hφ : Function.Bijective φ) (hadj : ∀ i j, J.Adj (φ i) (φ j) ↔ K33.Adj i j) :
    IsK33Graph J := by
  let e := Equiv.ofBijective φ hφ
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
  intro a b
  have ha : a = φ (e.symm a) := (e.apply_symm_apply a).symm
  have hb : b = φ (e.symm b) := (e.apply_symm_apply b).symm
  show K33.Adj (e.symm a) (e.symm b) ↔ J.Adj a b
  conv_rhs => rw [ha, hb]
  exact (hadj _ _).symm
end H
structure Sys {W V : Type*} [Fintype W] [Inhabited V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (X A B : Set V) : Prop where
  app : IsAppearance J G R
  conn : IsThreeConn J
  satA : ∀ u v w, J.Adj u v → J.Adj u w → v ≠ w →
    (hd R u v ∈ X ∨ hd R u v ∈ A) ∨ (hd R u w ∈ X ∨ hd R u w ∈ A)
  satB : ∀ u v w, J.Adj u v → J.Adj u w → v ≠ w →
    (hd R u v ∈ X ∨ hd R u v ∈ B) ∨ (hd R u w ∈ X ∨ hd R u w ∈ B)
  XA : ∀ z, z ∈ X → z ∉ A
  XB : ∀ z, z ∈ X → z ∉ B
  AB : ∀ z, z ∈ A → z ∉ B
  c3 : ∀ a b f, a ∈ A → b ∈ B → G.Adj a b → f ∈ X → G.Adj f a ∨ G.Adj f b
  c2 : ∀ u h1 h2 h3 h4, h1 ∈ appN J R u → h2 ∈ appN J R u → h1 ∈ A → h2 ∈ B →
    h3 ∈ appVerts J R → h4 ∈ appVerts J R → h3 ∈ X → h4 ∈ X → G.Adj h2 h3 → G.Adj h3 h4 →
    G.Adj h4 h1 → ¬ G.Adj h1 h3 → ¬ G.Adj h2 h4 → False
def TriadX {W V : Type*} [Inhabited V] (J : SimpleGraph W) (R : W → W → List V) (X : Set V)
    (u : W) : Prop :=
  ∀ x x', J.Adj u x → J.Adj u x' → hd R u x ∈ X → hd R u x' ∈ X → x = x'
section S
variable {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] {J : SimpleGraph W}
  {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V}
theorem Sys.swap (S : Sys G J R X A B) : Sys G J R X B A where
  app := S.app
  conn := S.conn
  satA := S.satB
  satB := S.satA
  XA := S.XB
  XB := S.XA
  AB := fun z hz hz' => S.AB z hz' hz
  c3 := fun a b f ha hb hab hf => (S.c3 b a f hb ha hab.symm hf).symm
  c2 := fun u h1 h2 h3 h4 n1 n2 a1 b2 m3 m4 x3 x4 a23 a34 a41 n13 n24 =>
    S.c2 u h2 h1 h4 h3 n2 n1 b2 a1 m4 m3 x4 x3 a41.symm a34.symm a23.symm n24 n13
theorem Sys.third (S : Sys G J R X A B) {u a b c : W} (hua : J.Adj u a) (hub : J.Adj u b)
    (huc : J.Adj u c) (hca : c ≠ a) (hcb : c ≠ b) (ha : hd R u a ∈ A) (hb : hd R u b ∈ B) :
    hd R u c ∈ X := by
  have s1 := S.satA u b c hub huc hcb.symm
  have s2 := S.satB u a c hua huc hca.symm
  have nb1 : ¬ (hd R u b ∈ X ∨ hd R u b ∈ A) := by
    rintro (h | h)
    · exact S.XB _ h hb
    · exact S.AB _ h hb
  have na1 : ¬ (hd R u a ∈ X ∨ hd R u a ∈ B) := by
    rintro (h | h)
    · exact S.XA _ h ha
    · exact S.AB _ ha h
  rcases s1 with h | h
  · exact absurd h nb1
  rcases s2 with h' | h'
  · exact absurd h' na1
  rcases h with h | h
  · exact h
  rcases h' with h' | h'
  · exact h'
  exact absurd h' (S.AB _ h)
theorem Sys.three_X (S : Sys G J R X A B) {u a b c : W} (hua : J.Adj u a) (hub : J.Adj u b)
    (huc : J.Adj u c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    hd R u a ∈ X ∨ hd R u b ∈ X ∨ hd R u c ∈ X := by
  by_contra hno
  push Not at hno
  obtain ⟨na, nb, nc⟩ := hno
  have p1 := S.satA u a b hua hub hab
  have p2 := S.satA u a c hua huc hac
  have p3 := S.satA u b c hub huc hbc
  have q1 := S.satB u a b hua hub hab
  have q2 := S.satB u a c hua huc hac
  have q3 := S.satB u b c hub huc hbc
  have AB := S.AB
  simp only [na, nb, nc, false_or] at p1 p2 p3 q1 q2 q3
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;>
  rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> rcases q3 with q3 | q3 <;>
  first
  | exact AB _ p1 q1 | exact AB _ p1 q2 | exact AB _ p1 q3
  | exact AB _ p2 q1 | exact AB _ p2 q2 | exact AB _ p2 q3
  | exact AB _ p3 q1 | exact AB _ p3 q2 | exact AB _ p3 q3
theorem Sys.nbrs3 (S : Sys G J R X A B) (u : W) :
    ∃ a b c, J.Adj u a ∧ J.Adj u b ∧ J.Adj u c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨w, hw⟩ : ∃ w, w ≠ u := by
    by_contra hno
    push Not at hno
    have := S.conn.1
    have h1 : (Finset.univ : Finset W) ⊆ {u} := by intro x _; simp [hno x]
    have := Finset.card_le_card h1
    rw [Finset.card_univ, Finset.card_singleton] at this
    omega
  obtain ⟨a, ha, -, -⟩ := three_nbrs S.conn u w w hw hw
  obtain ⟨b, hb, hba, -⟩ := three_nbrs S.conn u a a ha.ne.symm ha.ne.symm
  obtain ⟨c, hc, hca, hcb⟩ := three_nbrs S.conn u a b ha.ne.symm hb.ne.symm
  exact ⟨a, b, c, ha, hb, hc, hba.symm, hca.symm, hcb.symm⟩
theorem Sys.has_X (S : Sys G J R X A B) (u : W) : ∃ y, J.Adj u y ∧ hd R u y ∈ X := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := S.nbrs3 u
  rcases S.three_X ha hb hc hab hac hbc with h | h | h
  · exact ⟨a, ha, h⟩
  · exact ⟨b, hb, h⟩
  · exact ⟨c, hc, h⟩
theorem Sys.triad_A (S : Sys G J R X A B) {u : W} (T : TriadX J R X u) :
    ∃ n, J.Adj u n ∧ hd R u n ∈ A := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := S.nbrs3 u
  by_contra hno
  push Not at hno
  have p1 := S.satA u a b ha hb hab
  have p2 := S.satA u a c ha hc hac
  have p3 := S.satA u b c hb hc hbc
  simp only [hno a ha, hno b hb, hno c hc, or_false] at p1 p2 p3
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rcases p3 with p3 | p3 <;>
  first
  | exact hab (T a b ha hb p1 p3) | exact hac (T a c ha hc p1 p3)
  | exact hab (T a b ha hb p2 p3) | exact hac (T a c ha hc p2 p3)
  | exact hbc (T b c hb hc p1 p3) | exact hbc (T b c hb hc p1 p2)
  | exact hab (T a b ha hb p1 p1) | exact hac (T a c ha hc p2 p2)
  | exact hbc (T b c hb hc p3 p3)
  | exact hab (T a b ha hb p2 p1) | exact hac (T a c ha hc p1 p2)
theorem Sys.triad_cover (S : Sys G J R X A B) {u a n1 n2 : W} (T : TriadX J R X u)
    (hua : J.Adj u a) (hu1 : J.Adj u n1) (hu2 : J.Adj u n2) (hx : hd R u a ∈ X)
    (h1 : hd R u n1 ∈ A) (h2 : hd R u n2 ∈ B) : ∀ y, J.Adj u y → y = a ∨ y = n1 ∨ y = n2 := by
  intro y hy
  by_cases e1 : y = n1
  · exact Or.inr (Or.inl e1)
  by_cases e2 : y = n2
  · exact Or.inr (Or.inr e2)
  exact Or.inl (T y a hy hua (S.third hu1 hu2 hy e1 e2 h1 h2) hx)
end S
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
namespace SPGT.S61L
theorem claim3_proof {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (h₁ h₂ f : V) (h1X : h₁ ∈ Xone G Q) (h2X : h₂ ∈ Xtwo G Q)
    (a12 : G.Adj h₁ h₂) (hf : f ∈ Ycomp G Q) : G.Adj f h₁ ∨ G.Adj f h₂ := by
  obtain ⟨hG, -, -, hQ, hQ2, -⟩ := hS
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := hcon
  have hnd := hQ.2.1
  have ha : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hz : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have e1 := xone_adj hnd h1X ha
  have e2 := xtwo_adj hnd h2X hz
  have f1 : f ≠ h₁ := (xone_ne_ycomp h1X hf).symm
  have f2 : f ≠ h₂ := (xtwo_ne_ycomp h2X hf).symm
  have h12 : h₁ ≠ h₂ := G.ne_of_adj a12
  have hq : IsInducedPath Gᶜ [h₂, f, h₁] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨f2.symm, h12.symm⟩, f1⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [SimpleGraph.compl_adj, f1, f2, h12, f1.symm, f2.symm, h12.symm, n1, n2, a12,
          a12.symm, G.adj_comm f, G.adj_comm h₂ f, G.adj_comm h₁ f, G.adj_comm h₂ h₁]
  have hd : ∀ x ∈ Q, x ∉ [h₂, f, h₁] := by
    intro x hx hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact xtwo_notQ hQ hQ2 h2X hx
    · exact ycomp_notQ hf hx
    · exact xone_notQ hQ hQ2 h1X hx
  have hc : ∀ x ∈ Q, ∀ y ∈ [h₂, f, h₁], Gᶜ.Adj x y ↔
      (Q.getLast? = some x ∧ [h₂, f, h₁].head? = some y) ∨
        (Q.head? = some x ∧ [h₂, f, h₁].getLast? = some y) := by
    intro x hx y hy
    have hxy : x ≠ y := fun e => hd x hx (e ▸ hy)
    rw [SimpleGraph.compl_adj, ha, hz]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq]
    rcases hy with rfl | rfl | rfl
    · rw [G.adj_comm, e2 x hx]
      constructor
      · rintro ⟨-, h⟩; left; exact ⟨(not_not.1 h).symm, rfl⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact ⟨hxy, not_not.2 h.symm⟩
        · exact absurd h h12
    · rw [G.adj_comm]
      simp only [hf x hx, not_true_eq_false, and_false, false_iff, not_or, not_and]
      exact ⟨fun _ h => f2 h.symm, fun _ h => f1 h.symm⟩
    · rw [G.adj_comm, e1 x hx]
      constructor
      · rintro ⟨-, h⟩; right; exact ⟨(not_not.1 h).symm, rfl⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h.symm h12
        · exact ⟨hxy, not_not.2 h.symm⟩
  have hev := hole_even (berge_compl hG) hQ hq hd hc (by simp; omega)
  simp only [List.length_cons, List.length_nil] at hev
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := hev
  omega
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section G1
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} [Inhabited V]
theorem len2_adj (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) (h2 : (R u v).length = 2) :
    G.Adj (hd R u v) (hd R v u) := by
  have hip := rung_ip hR h
  have hpos : 0 < (R u v).length := by omega
  have e0 : (R u v)[0] = hd R u v := by
    have := hd_head hR h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at this
    exact Option.some_inj.1 this
  have eL : (R u v)[(R u v).length - 1] = hd R v u := by
    have := hd_last hR h
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some_inj.1 this
  have key := hip.2.2 ⟨0, hpos⟩ ⟨(R u v).length - 1, by omega⟩
  simp only [List.get_eq_getElem] at key
  rw [e0, eL] at key
  exact key.2 (Or.inl (by simp; omega))
theorem par4 (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hbc : J.Adj b c)
    (hcd : J.Adj c d) (hda : J.Adj d a) :
    Even ((R a b).length + (R b c).length + (R c d).length + (R d a).length) := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  apply ZMod.natCast_eq_zero_iff_even.mp
  push_cast
  rw [← hcol _ _ hab, ← hcol _ _ hbc, ← hcol _ _ hcd, ← hcol _ _ hda]
  generalize col a = x; generalize col b = y; generalize col c = z; generalize col d = w
  revert x y z w; decide
theorem nmeet (hR : IsAppearance J G R) {u x w y : W} (hux : J.Adj u x) (hwy : J.Adj w y)
    (h1 : u ≠ w) (h2 : u ≠ y) (h3 : x ≠ w) (h4 : x ≠ y) : ¬ G.Adj (hd R u x) (hd R w y) := by
  intro h
  rcases meet hR hux hwy h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h2 e
theorem lsym (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) {n : ℕ} (hl : (R u v).length = n) :
    (R v u).length = n := by rw [len_symm hR h, hl]
theorem hd_sing (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) (hs : (R v u).length = 1) :
    hd R u v = hd R v u := (single_eq hR h.symm hs).symm
end G1
section C4
variable {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] {J : SimpleGraph W}
  {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V}
theorem meet_e (S : Sys G J R X A B) {b v1 v2 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (d12 : v1 ≠ v2) (e1A : hd R b v1 ∈ A) (e2B : hd R b v2 ∈ B) {w y : W} (hwy : J.Adj w y)
    (hX : hd R w y ∈ X) :
    G.Adj (hd R w y) (hd R b v1) ∨ G.Adj (hd R w y) (hd R b v2) :=
  S.c3 _ _ _ e1A e2B (hd_adj S.app h1 h2 d12) hX
theorem claim4_abs (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) : TriadX J R X v3 := by
  have hR := S.app
  have P : ∀ y, J.Adj v3 y → hd R v3 y ∈ X →
      (y = b ∧ (R v3 b).length = 1) ∨ (y = v1 ∧ (R v3 v1).length = 1 ∧ (R b v1).length = 1) ∨
      (y = v2 ∧ (R v3 v2).length = 1 ∧ (R b v2).length = 1) := by
    intro y hy hX
    rcases meet_e S h1 h2 d12 e1A e2B hy hX with h | h
    · rcases meet hR hy h1 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, -⟩
      · exact absurd e.symm h3.ne
      · exact absurd e.symm d13
      · subst e; exact Or.inl ⟨rfl, s⟩
      · subst e; exact Or.inr (Or.inl ⟨rfl, s, s'⟩)
      · exact absurd e.symm d13
    · rcases meet hR hy h2 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, -⟩
      · exact absurd e.symm h3.ne
      · exact absurd e.symm d23
      · subst e; exact Or.inl ⟨rfl, s⟩
      · subst e; exact Or.inr (Or.inr ⟨rfl, s, s'⟩)
      · exact absurd e.symm d23
  intro x x' hx hx' hxX hx'X
  by_contra hne
  have c2 : (R v3 v1).length = 1 → (R b v1).length = 1 → (R v3 v2).length = 1 →
      (R b v2).length = 1 → J.Adj v3 v1 → J.Adj v3 v2 → hd R v3 v1 ∈ X → hd R v3 v2 ∈ X → False := by
    intro s1 s2 s3 s4 j1 j2 x1 x2
    refine S.c2 b (hd R b v1) (hd R b v2) (hd R v3 v2) (hd R v3 v1) (hd_N hR h1) (hd_N hR h2) e1A e2B
      (hd_app hR j2) (hd_app hR j1) x2 x1 ?_ ?_ ?_ ?_ ?_
    · rw [hd_sing hR h2 (lsym hR h2 s4), single_eq hR j2 s3]
      exact hd_adj hR h2.symm j2.symm h3.ne
    · exact hd_adj hR j2 j1 d12.symm
    · rw [hd_sing hR h1 (lsym hR h1 s2), single_eq hR j1 s1]
      exact hd_adj hR j1.symm h1.symm h3.ne.symm
    · exact nmeet hR h1 j2 h3.ne (h2.ne) d13 d12
    · exact nmeet hR h2 j1 h3.ne h1.ne d23 d12.symm
  have tb1 : (R v3 b).length = 1 → (R v3 v1).length = 1 → (R b v1).length = 1 → J.Adj v3 v1 → False :=
    fun s1 s2 s3 j => tri_single hR h1 j.symm h3 s3 (lsym hR j s2) (lsym hR h3.symm s1)
  have tb2 : (R v3 b).length = 1 → (R v3 v2).length = 1 → (R b v2).length = 1 → J.Adj v3 v2 → False :=
    fun s1 s2 s3 j => tri_single hR h2 j.symm h3 s3 (lsym hR j s2) (lsym hR h3.symm s1)
  rcases P x hx hxX with ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, s, s'⟩ <;>
  rcases P x' hx' hx'X with ⟨e', t⟩ | ⟨e', t, t'⟩ | ⟨e', t, t'⟩ <;>
  subst e <;> subst e' <;>
  first
  | exact hne rfl
  | exact tb1 s t t' hx'
  | exact tb1 t s s' hx
  | exact tb2 s t t' hx'
  | exact tb2 t s s' hx
  | exact c2 s s' t t' hx hx' hxX hx'X
  | exact c2 t t' s s' hx' hx hx'X hxX
theorem triad_AB (S : Sys G J R X A B) {u : W} (T : TriadX J R X u) :
    ∃ nX nA nB, J.Adj u nX ∧ J.Adj u nA ∧ J.Adj u nB ∧ hd R u nX ∈ X ∧ hd R u nA ∈ A ∧
      hd R u nB ∈ B ∧ (∀ y, J.Adj u y → y = nX ∨ y = nA ∨ y = nB) ∧ nX ≠ nA ∧ nX ≠ nB ∧ nA ≠ nB := by
  obtain ⟨nX, hX, xX⟩ := S.has_X u
  obtain ⟨nA, hA, xA⟩ := S.triad_A T
  obtain ⟨nB, hB, xB⟩ := S.swap.triad_A T
  refine ⟨nX, nA, nB, hX, hA, hB, xX, xA, xB, S.triad_cover T hX hA hB xX xA xB, ?_, ?_, ?_⟩
  · rintro rfl; exact S.XA _ xX xA
  · rintro rfl; exact S.XB _ xX xB
  · rintro rfl; exact S.AB _ xA xB
theorem len2_ex {l : List V} (h : l.length = 2) : ∃ p r, l = [p, r] := by
  match l, h with
  | [p, r], _ => exact ⟨p, r, rfl⟩
end C4
section C5
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Inhabited V]
  {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V}
theorem core5 (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) (T3 : TriadX J R X v3) (L2 : (R b v3).length = 2) (j31 : J.Adj v3 v1)
    (s31 : (R v3 v1).length = 1) (sb1 : (R b v1).length = 1) (x31 : hd R v3 v1 ∈ X)
    {nA nB : W} (hnA : J.Adj v3 nA) (hnB : J.Adj v3 nB) (hA : hd R v3 nA ∈ A)
    (hB : hd R v3 nB ∈ B) (cover : ∀ y, J.Adj v3 y → y = v1 ∨ y = nA ∨ y = nB)
    (bAB : b = nA ∨ b = nB) : IsK4Graph J ∧ (appVerts J R).ncard = 8 := by
  have hR := S.app
  have nAB : nA ≠ nB := by rintro rfl; exact S.AB _ hA hB
  have n1A : v1 ≠ nA := by rintro rfl; exact S.XA _ x31 hA
  have n1B : v1 ≠ nB := by rintro rfl; exact S.XB _ x31 hB
  have bv3 : b ≠ v3 := h3.ne
  have L2' : (R v3 b).length = 2 := lsym hR h3 L2
  have c3v3 : ∀ w y, J.Adj w y → hd R w y ∈ X → ∃ n, (n = nA ∨ n = nB) ∧ J.Adj v3 n ∧
      (w = v3 ∨ (w = n ∧ (R v3 n).length = 1) ∨ (y = v3 ∧ (R w y).length = 1) ∨
        (y = n ∧ (R w y).length = 1 ∧ (R v3 n).length = 1) ∨
        (w = n ∧ y = v3 ∧ (R w y).length = 2)) := by
    intro w y hwy hX
    rcases S.c3 _ _ _ hA hB (hd_adj hR hnA hnB nAB) hX with h | h
    · exact ⟨nA, Or.inl rfl, hnA, meet hR hwy hnA h⟩
    · exact ⟨nB, Or.inr rfl, hnB, meet hR hwy hnB h⟩
  obtain ⟨y2, hy2, f2X⟩ := S.has_X v2
  have sb2 : (R b v2).length = 1 := by
    by_contra hl
    have P : (y2 = v1 ∧ (R v2 y2).length = 1) ∨ (y2 = b ∧ (R v2 y2).length = 2) := by
      rcases meet_e S h1 h2 d12 e1A e2B hy2 f2X with h | h
      · rcases meet hR hy2 h1 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, s, -⟩ | ⟨e, -⟩
        · exact absurd e.symm h2.ne
        · exact absurd e.symm d12
        · subst e; exact absurd (lsym hR hy2 s) hl
        · exact Or.inl ⟨e, s⟩
        · exact absurd e.symm d12
      · rcases meet hR hy2 h2 h with e | ⟨-, s⟩ | ⟨e, s⟩ | ⟨e, -⟩ | ⟨-, e, s⟩
        · exact absurd e.symm h2.ne
        · exact absurd s hl
        · subst e; exact absurd (lsym hR hy2 s) hl
        · exact absurd e hy2.ne.symm
        · exact Or.inr ⟨e, s⟩
    obtain ⟨n, hn, jn, Q⟩ := c3v3 v2 y2 hy2 f2X
    rcases P with ⟨e, s⟩ | ⟨e, s⟩ <;> subst y2
    · rcases Q with e | ⟨e, s'⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · exact d23 e
      · subst n
        exact tri_single hR hy2.symm jn.symm j31.symm (lsym hR hy2 s) (lsym hR jn s')
          (lsym hR j31 s31)
      · exact d13 e
      · subst n; rcases hn with h | h
        · exact n1A h
        · exact n1B h
      · exact d13 e
    · rcases Q with e | ⟨e, s'⟩ | ⟨e, -⟩ | ⟨e, -, s''⟩ | ⟨-, e, -⟩
      · exact d23 e
      · subst n
        have := par3 hR h2 jn.symm h3
        rw [lsym hR hy2 s, lsym hR jn s', L2] at this
        exact absurd this (by decide)
      · exact bv3 e
      · subst n; rw [L2'] at s''; exact absurd s'' (by decide)
      · exact bv3 e
  have e2' : hd R v2 b ∈ B := by rw [← hd_sing hR h2 (lsym hR h2 sb2)]; exact e2B
  have e1' : hd R v1 b ∈ A := by rw [← hd_sing hR h1 (lsym hR h1 sb1)]; exact e1A
  have step : J.Adj v3 v2 ∧ (R v3 v2).length = 1 ∧ (v2 = nA ∨ v2 = nB) := by
    obtain ⟨n, hn, jn, Q⟩ := c3v3 v2 y2 hy2 f2X
    have yb : y2 ≠ b := by rintro rfl; exact S.XB _ f2X e2'
    rcases Q with e | ⟨e, s'⟩ | ⟨e, s'⟩ | ⟨e, s', s''⟩ | ⟨e, e', s'⟩
    · exact absurd e d23
    · subst n; exact ⟨jn, s', hn⟩
    · subst y2
      have : hd R v3 v2 ∈ X := by rw [hd_sing hR hy2.symm s']; exact f2X
      exact absurd (T3 v2 v1 hy2.symm j31 this x31) d12.symm
    · subst y2
      have nb : n ≠ b := fun h => yb h
      have := par4 hR h2 hy2 jn.symm h3.symm
      rw [sb2, s', lsym hR jn s'', L2'] at this
      exact absurd this (by decide)
    · subst n; subst y2
      have := par3 hR h2 hy2 h3
      rw [sb2, s', L2] at this
      exact absurd this (by decide)
  obtain ⟨j32, s32, v2AB⟩ := step
  have hAB : (nA = b ∧ nB = v2) ∨ (nA = v2 ∧ nB = b) := by
    rcases bAB with e | e <;> rcases v2AB with e' | e'
    · exact absurd (e.trans e'.symm) h2.ne
    · exact Or.inl ⟨e.symm, e'.symm⟩
    · exact Or.inr ⟨e'.symm, e.symm⟩
    · exact absurd (e.trans e'.symm) h2.ne
  have c3' : ∀ f, f ∈ X → G.Adj f (hd R v3 b) ∨ G.Adj f (hd R v3 v2) := by
    intro f hf
    rcases hAB with ⟨e, e'⟩ | ⟨e, e'⟩ <;> subst e <;> subst e'
    · exact S.c3 _ _ _ hA hB (hd_adj hR hnA hnB nAB) hf
    · exact (S.c3 _ _ _ hA hB (hd_adj hR hnA hnB nAB) hf).symm
  have cov3 : ∀ y, J.Adj v3 y → y = v1 ∨ y = b ∨ y = v2 := by
    intro y hy
    rcases cover y hy with e | e | e
    · exact Or.inl e
    · rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inl (e.trans e1))
      · exact Or.inr (Or.inr (e.trans e1))
    · rcases hAB with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inr (e.trans e2))
      · exact Or.inr (Or.inl (e.trans e2))
  have bdeg : ∀ w, J.Adj b w → w = v1 ∨ w = v2 ∨ w = v3 := by
    intro w hw
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2, n3⟩ := hno
    have hX := S.third h1 h2 hw n1 n2 e1A e2B
    rcases c3' _ hX with h | h
    · rcases meet hR hw h3.symm h with e | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · exact bv3 e
      · rw [L2'] at s; exact absurd s (by decide)
      · exact n3 e
      · exact hw.ne e.symm
      · exact n3 e
    · exact nmeet hR hw j32 bv3 h2.ne n3 n2 h
  have allW : ∀ w, w = b ∨ w = v1 ∨ w = v2 ∨ w = v3 := by
    have key := all_in_closed S.conn (S := {v1, v2}) Finset.card_le_two (C := {b, v3}) (b := b)
      (by simp) (by simp [h1.ne, h2.ne]) (by
        intro x hx hxS y hxy hyS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
        rcases hx with rfl | hx
        · rcases bdeg y hxy with e | e | e
          · exact absurd e hyS.1
          · exact absurd e hyS.2
          · exact Or.inr e
        · rw [Set.mem_singleton_iff] at hx; subst hx
          rcases cov3 y hxy with e | e | e
          · exact absurd e hyS.1
          · exact Or.inl e
          · exact absurd e hyS.2)
    intro w
    by_cases hw1 : w = v1
    · exact Or.inr (Or.inl hw1)
    by_cases hw2 : w = v2
    · exact Or.inr (Or.inr (Or.inl hw2))
    rcases key w (by simp [hw1, hw2]) with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr e))
  have j12 : J.Adj v1 v2 := by
    obtain ⟨a, b', c, ha, hb, hc, hab, hac, hbc⟩ := S.nbrs3 v1
    by_contra hn
    have f : ∀ z, J.Adj v1 z → z = b ∨ z = v3 := by
      intro z hz
      rcases allW z with e | e | e | e
      · exact Or.inl e
      · subst z; exact absurd hz (SimpleGraph.irrefl _)
      · subst z; exact absurd hz hn
      · exact Or.inr e
    rcases f a ha with e1 | e1 <;> rcases f b' hb with e2 | e2 <;> rcases f c hc with e3 | e3 <;>
    first
    | exact hab (e1.trans e2.symm) | exact hac (e1.trans e3.symm) | exact hbc (e2.trans e3.symm)
  have f2v : y2 = v1 := by
    rcases allW y2 with e | e | e | e
    · subst y2; exact absurd f2X (fun h => S.XB _ h e2')
    · exact e
    · subst y2; exact absurd hy2 (SimpleGraph.irrefl _)
    · subst y2
      have : hd R v3 v2 ∈ X := by rw [hd_sing hR hy2.symm (lsym hR j32 s32)]; exact f2X
      exact absurd (T3 v2 v1 j32 j31 this x31) d12.symm
  subst y2
  have ns12 : (R v1 v2).length ≠ 1 := fun s =>
    tri_single hR j12 j32.symm j31.symm s (lsym hR j32 s32) (lsym hR j31 s31)
  have hB12 : hd R v1 v2 ∈ B := by
    rcases S.satB v1 b v2 h1.symm j12 h2.ne with (h | h) | (h | h)
    · exact absurd h (S.XA _ · e1')
    · exact absurd h (S.AB _ e1')
    · exfalso
      rcases c3' _ h with h' | h'
      · exact nmeet hR j12 h3.symm d13 h1.ne.symm d23 h2.ne.symm h'
      · rcases meet hR j12 j32 h' with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, s, -⟩ | ⟨e, -⟩
        · exact d13 e
        · exact d12 e
        · exact d23 e
        · exact ns12 s
        · exact d12 e
    · exact h
  have L12 : (R v1 v2).length = 2 := by
    rcases S.c3 _ _ _ e1' hB12 (hd_adj hR h1.symm j12 h2.ne) f2X with h | h
    · rcases meet hR hy2 h1.symm h with e | ⟨e, -⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e d12.symm
      · exact absurd e.symm h2.ne
      · exact absurd (lsym hR hy2 s) ns12
      · exact absurd e.symm h1.ne
      · exact absurd e.symm h2.ne
    · rcases meet hR hy2 j12 h with e | ⟨-, s⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨-, -, s⟩
      · exact absurd e d12.symm
      · exact absurd s ns12
      · exact absurd (lsym hR hy2 s) ns12
      · exact absurd e d12
      · exact lsym hR hy2 s
  have hK : IsK4Graph J := by
    apply k4_of
    · intro a c
      refine ⟨fun h => h.ne, fun hne => ?_⟩
      rcases allW a with rfl | rfl | rfl | rfl <;> rcases allW c with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm
      | exact h3.symm | exact j12 | exact j12.symm | exact j31 | exact j31.symm | exact j32
      | exact j32.symm
    · exact card4 h1.ne h2.ne h3.ne d12 d13 d23 allW
  refine ⟨hK, ?_⟩
  obtain ⟨p, r, hp⟩ := len2_ex L12
  obtain ⟨s, q, hs⟩ := len2_ex L2
  exact ncard8 hR hK h1.ne h3.ne h2.ne d13 d12 d23.symm (single_R hR h1 sb1)
    (single_R hR j31.symm (lsym hR j31 s31)) (single_R hR j32 s32)
    (single_R hR h2.symm (lsym hR h2 sb2)) hp hs
theorem claim5_abs (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) :
    ((R b v3).length = 1 ∧ TriadX J R X b) ∨ (IsK4Graph J ∧ (appVerts J R).ncard = 8) := by
  have hR := S.app
  have T3 := claim4_abs S h1 h2 h3 d12 d13 d23 e1A e2B
  have e3X : hd R b v3 ∈ X := S.third h1 h2 h3 d13.symm d23.symm e1A e2B
  obtain ⟨nX, nA, nB, hnX, hnA, hnB, xX, xA, xB, cover, dXA, dXB, dAB⟩ := triad_AB S T3
  by_cases hs : (R b v3).length = 1
  · left
    refine ⟨hs, ?_⟩
    have x3 : hd R v3 b ∈ X := by rw [← single_eq hR h3 hs]; exact e3X
    have nAb : nA ≠ b := by rintro rfl; exact S.XA _ x3 xA
    have nBb : nB ≠ b := by rintro rfl; exact S.XB _ x3 xB
    exact claim4_abs S hnA hnB h3.symm dAB nAb nBb xA xB
  · right
    have hL : (R b v3).length = 2 ∧ (b = nA ∨ b = nB) := by
      rcases S.c3 _ _ _ xA xB (hd_adj hR hnA hnB dAB) e3X with h | h
      · rcases meet hR h3 hnA h with e | ⟨e, s⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -, s⟩
        · exact absurd e h3.ne
        · subst e; exact absurd (lsym hR hnA s) hs
        · exact absurd s hs
        · exact absurd e hnA.ne
        · exact ⟨s, Or.inl e⟩
      · rcases meet hR h3 hnB h with e | ⟨e, s⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -, s⟩
        · exact absurd e h3.ne
        · subst e; exact absurd (lsym hR hnB s) hs
        · exact absurd s hs
        · exact absurd e hnB.ne
        · exact ⟨s, Or.inr e⟩
    obtain ⟨L2, bAB⟩ := hL
    rcases meet_e S h1 h2 d12 e1A e2B hnX xX with h | h
    · rcases meet hR hnX h1 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, -⟩
      · exact absurd e.symm h3.ne
      · exact absurd e.symm d13
      · subst e
        rcases bAB with e | e
        · exact absurd e dXA
        · exact absurd e dXB
      · subst nX
        exact core5 S h1 h2 h3 d12 d13 d23 e1A e2B T3 L2 hnX s s' xX hnA hnB xA xB cover bAB
      · exact absurd e.symm d13
    · rcases meet hR hnX h2 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, -⟩
      · exact absurd e.symm h3.ne
      · exact absurd e.symm d23
      · subst e
        rcases bAB with e | e
        · exact absurd e dXA
        · exact absurd e dXB
      · subst nX
        exact core5 S.swap h2 h1 h3 d12.symm d23 d13 e2B e1A T3 L2 hnX s s' xX hnB hnA xB xA
          (fun y hy => (cover y hy).imp_right Or.symm) bAB.symm
      · exact absurd e.symm d23
end C5
def Config1X {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (X : Set V) : Prop :=
  IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
    ∃ a b c d : V, R w₁ w₂ = [a] ∧ R w₂ w₃ = [b] ∧ R w₃ w₄ = [c] ∧ R w₄ w₁ = [d] ∧
      (∀ x ∈ appVerts J R, x ∈ X → x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      ¬ (a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X)
def K33X {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (X A B : Set V) : Prop :=
  ∃ φ : Fin 3 ⊕ Fin 3 → W, Function.Bijective φ ∧ (∀ i j, J.Adj (φ i) (φ j) ↔ K33.Adj i j) ∧
    ∃ ε : Fin 3 → Fin 3 → V, (∀ i j, R (φ (Sum.inl i)) (φ (Sum.inr j)) = [ε i j]) ∧
      ∀ i : Fin 3, ε i i ∈ X ∧ ε i (i + 1) ∈ A ∧ ε i (i + 2) ∈ B
def HoldsX {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (X A B : Set V) : Prop :=
  Config1X J R X ∨ (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨ K33X J R X A B
theorem K33X_swap {W V : Type*} {J : SimpleGraph W} {R : W → W → List V} {X A B : Set V}
    (h : K33X J R X B A) : K33X J R X A B := by
  obtain ⟨φ, hb, hadj, ε, hR, hc⟩ := h
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 3 ⊕ Fin 3 := Equiv.sumCongr (Equiv.neg (Fin 3)) (Equiv.neg (Fin 3))
  refine ⟨φ ∘ e, hb.comp e.bijective, ?_, fun i j => ε (-i) (-j), ?_, ?_⟩
  · intro i j
    simp only [Function.comp_apply]
    rw [hadj]
    rcases i with i | i <;> rcases j with j | j <;> simp [e]
  · intro i j
    simp only [Function.comp_apply, e, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.neg_apply]
    exact hR _ _
  · intro i
    have k1 : -(i + 1) = -i + 2 := by revert i; decide
    have k2 : -(i + 2) = -i + 1 := by revert i; decide
    obtain ⟨a, b, c⟩ := hc (-i)
    refine ⟨a, ?_, ?_⟩
    · show ε (-i) (-(i + 1)) ∈ A
      rw [k1]; exact c
    · show ε (-i) (-(i + 2)) ∈ B
      rw [k2]; exact b
theorem HoldsX_swap {W V : Type*} {J : SimpleGraph W} {R : W → W → List V} {X A B : Set V}
    (h : HoldsX J R X B A) : HoldsX J R X A B := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (K33X_swap h))
section C6
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Inhabited V]
  {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V}
theorem loc (hR : IsAppearance J G R) {p q u y : W} (hpq : J.Adj p q) (huy : J.Adj u y) {x : V}
    (hx : x ∈ R p q) (h : G.Adj x (hd R u y)) : s(p, q) = s(u, y) ∨ x = hd R p q ∨ x = hd R q p := by
  by_cases hs : s(p, q) = s(u, y)
  · exact Or.inl hs
  obtain ⟨t, ht, -, hxN, -⟩ := adj_cross hR hpq huy hs hx (hd_mem hR huy) h
  rcases ht with rfl | rfl
  · have := (memN hR hpq hx).1 hxN
    rw [hd_head hR hpq] at this
    exact Or.inr (Or.inl (Option.some_inj.1 this).symm)
  · have hx' : x ∈ R t p := (mem_rev hR hpq).2 hx
    have := (memN hR hpq.symm hx').1 hxN
    rw [hd_head hR hpq.symm] at this
    exact Or.inr (Or.inr (Option.some_inj.1 this).symm)
theorem longX (S : Sys G J R X A B) {b v1 v2 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (d12 : v1 ≠ v2) (e1A : hd R b v1 ∈ A) (e2B : hd R b v2 ∈ B) (lb1 : (R b v1).length ≠ 1)
    (lb2 : (R b v2).length ≠ 1) :
    ∀ y, J.Adj v1 y → hd R v1 y ∈ X → y = b ∧ (R v1 b).length = 2 := by
  have hR := S.app
  intro y hy hX
  rcases meet_e S h1 h2 d12 e1A e2B hy hX with h | h
  · rcases meet hR hy h1 h with e | ⟨-, s⟩ | ⟨e, s⟩ | ⟨e, -⟩ | ⟨-, e, s⟩
    · exact absurd e.symm h1.ne
    · exact absurd s lb1
    · subst e; exact absurd (lsym hR hy s) lb1
    · exact absurd e hy.ne.symm
    · subst e; exact ⟨rfl, s⟩
  · rcases meet hR hy h2 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, -, s⟩ | ⟨e, -⟩
    · exact absurd e.symm h1.ne
    · exact absurd e d12
    · subst e; exact absurd (lsym hR hy s) lb1
    · exact absurd s lb2
    · exact absurd e d12
theorem both_long (S : Sys G J R X A B) {b v1 v2 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (d12 : v1 ≠ v2) (e1A : hd R b v1 ∈ A) (e2B : hd R b v2 ∈ B) (lb1 : (R b v1).length ≠ 1)
    (lb2 : (R b v2).length ≠ 1) : False := by
  have hR := S.app
  have F1 := longX S h1 h2 d12 e1A e2B lb1 lb2
  have F2 := longX S.swap h2 h1 d12.symm e2B e1A lb2 lb1
  have T2 : TriadX J R X v2 := fun x x' hx hx' hX hX' => (F2 x hx hX).1.trans (F2 x' hx' hX').1.symm
  obtain ⟨nX, nA, nB, hnX, hnA, hnB, xX, xA, xB, -, dXA, dXB, dAB⟩ := triad_AB S T2
  have enX : nX = b := (F2 nX hnX xX).1
  subst nX
  obtain ⟨y1, hy1, f1X⟩ := S.has_X v1
  obtain ⟨ey, L1⟩ := F1 y1 hy1 f1X
  subst y1
  obtain ⟨-, L2⟩ := F2 b hnX xX
  have key : ∀ n, J.Adj v2 n → n ≠ b → G.Adj (hd R v1 b) (hd R v2 n) → False := by
    intro n hn hnb h
    rcases meet hR hy1 hn h with e | ⟨e, s⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
    · exact d12 e
    · subst e
      have := par3 hR h1 hn.symm h2
      rw [lsym hR hy1 L1, lsym hR hn s, lsym hR h2.symm L2] at this
      exact absurd this (by decide)
    · exact h2.ne e
    · exact hnb e.symm
    · exact h2.ne e
  rcases S.c3 _ _ _ xA xB (hd_adj hR hnA hnB dAB) f1X with h | h
  · exact key nA hnA (Ne.symm dXA) h
  · exact key nB hnB (Ne.symm dXB) h
theorem core6 (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) (sb1 : (R b v1).length = 1) (lb2 : (R b v2).length ≠ 1)
    (sb3 : (R b v3).length = 1) (Tb : TriadX J R X b) : HoldsX J R X A B := by
  have hR := S.app
  have T3 := claim4_abs S h1 h2 h3 d12 d13 d23 e1A e2B
  have e3X : hd R b v3 ∈ X := S.third h1 h2 h3 d13.symm d23.symm e1A e2B
  have x3 : hd R v3 b ∈ X := by rw [← single_eq hR h3 sb3]; exact e3X
  have e1' : hd R v1 b ∈ A := by rw [← single_eq hR h1 sb1]; exact e1A
  by_cases hall : ∀ y, J.Adj v2 y → hd R v2 y ∈ X → y = b
  · obtain ⟨y2, hy2, f2X⟩ := S.has_X v2
    have T2 : TriadX J R X v2 := fun x x' hx hx' hX hX' => (hall x hx hX).trans (hall x' hx' hX').symm
    obtain ⟨nX, nA, nB, hnX, hnA, hnB, xX, xA, xB, -, dXA, dXB, dAB⟩ := triad_AB S T2
    have enX : nX = b := hall nX hnX xX
    subst nX
    rcases claim5_abs S hnA hnB hnX dAB (Ne.symm dXA) (Ne.symm dXB) xA xB with h | h
    · exact absurd (lsym hR hnX h.1) lb2
    · exact Or.inr (Or.inl h)
  push Not at hall
  obtain ⟨y2, hy2, f2X, y2b⟩ := hall
  have Fv2 : ∀ y, J.Adj v2 y → hd R v2 y ∈ X → y ≠ b → y = v1 ∧ (R v2 y).length = 1 := by
    intro y hy hX hyb
    rcases meet_e S h1 h2 d12 e1A e2B hy hX with h | h
    · rcases meet hR hy h1 h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, s, -⟩ | ⟨e, -⟩
      · exact absurd e.symm h2.ne
      · exact absurd e d12.symm
      · exact absurd e hyb
      · exact ⟨e, s⟩
      · exact absurd e d12.symm
    · rcases meet hR hy h2 h with e | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · exact absurd e.symm h2.ne
      · exact absurd s lb2
      · exact absurd e hyb
      · exact absurd e hy.ne.symm
      · exact absurd e hyb
  obtain ⟨ey, s21⟩ := Fv2 y2 hy2 f2X y2b
  subst y2
  have e2n : hd R v2 b ∉ X := by
    intro hX
    have L22 : (R b v2).length = 2 := by
      rcases meet_e S h1 h2 d12 e1A e2B h2.symm hX with h | h
      · rcases meet hR h2.symm h1 h with e | ⟨e, -⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd e.symm h2.ne
        · exact absurd e d12.symm
        · exact absurd (lsym hR h2.symm s) lb2
        · exact absurd e h1.ne
        · exact absurd e d12.symm
      · rcases meet hR h2.symm h2 h with e | ⟨-, s⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨-, -, s⟩
        · exact absurd e.symm h2.ne
        · exact absurd s lb2
        · exact absurd (lsym hR h2.symm s) lb2
        · exact absurd e h2.ne
        · exact lsym hR h2.symm s
    refine S.c2 b (hd R b v1) (hd R b v2) (hd R v2 b) (hd R v2 v1) (hd_N hR h1) (hd_N hR h2) e1A e2B
      (hd_app hR h2.symm) (hd_app hR hy2) hX f2X (len2_adj hR h2 L22)
      (hd_adj hR h2.symm hy2 h1.ne) ?_ ?_ ?_
    · rw [single_eq hR hy2 s21, single_eq hR h1 sb1]
      exact hd_adj hR hy2.symm h1.symm h2.ne.symm
    · intro h
      rcases meet hR h1 h2.symm h with e | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · exact h2.ne e
      · rw [lsym hR h2 L22] at s; exact absurd s (by decide)
      · exact d12 e
      · exact h1.ne e.symm
      · exact d12 e
    · intro h
      rcases meet hR h2 hy2 h with e | ⟨e, -⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact h2.ne e
      · exact h1.ne e
      · exact lb2 s
      · exact d12 e.symm
      · exact h1.ne e
  have T2 : TriadX J R X v2 := by
    have f : ∀ x, J.Adj v2 x → hd R v2 x ∈ X → x = v1 := by
      intro x hx hX
      by_cases hxb : x = b
      · subst x; exact absurd hX e2n
      · exact (Fv2 x hx hX hxb).1
    exact fun x x' hx hx' hX hX' => (f x hx hX).trans (f x' hx' hX').symm
  obtain ⟨nX2, nA2, nB2, hnX2, hnA2, hnB2, xX2, xA2, xB2, cov2, dXA2, dXB2, dAB2⟩ := triad_AB S T2
  have e2 : nX2 = v1 := T2 _ _ hnX2 hy2 xX2 f2X
  subst nX2
  obtain ⟨nX3, nA3, nB3, hnX3, hnA3, hnB3, xX3, xA3, xB3, cov3, dXA3, dXB3, dAB3⟩ := triad_AB S T3
  have e3 : nX3 = b := T3 _ _ hnX3 h3.symm xX3 x3
  subst nX3
  have step : J.Adj v3 v2 ∧ (R v3 v2).length = 1 := by
    have key : ∀ n, J.Adj v3 n → n ≠ b → G.Adj (hd R v2 v1) (hd R v3 n) →
        J.Adj v3 v2 ∧ (R v3 v2).length = 1 := by
      intro n hn hnb h
      rcases meet hR hy2 hn h with e | ⟨e, s⟩ | ⟨e, -⟩ | ⟨e, -, s⟩ | ⟨e, e', -⟩
      · exact absurd e d23
      · subst n; exact ⟨hn, s⟩
      · exact absurd e d13
      · subst n
        exact absurd (tri_single hR h1 hn.symm h3 sb1 (lsym hR hn s) sb3) id
      · exact absurd e' d13
    rcases S.c3 _ _ _ xA3 xB3 (hd_adj hR hnA3 hnB3 dAB3) f2X with h | h
    · exact key nA3 hnA3 (Ne.symm dXA3) h
    · exact key nB3 hnB3 (Ne.symm dXB3) h
  obtain ⟨j32, s32⟩ := step
  have n32 : hd R v3 v2 ∉ X := fun h => h2.ne (T3 _ _ h3.symm j32 x3 h)
  have bAB2 : b = nA2 ∨ b = nB2 := by
    rcases cov2 b h2.symm with e | e | e
    · exact absurd e h1.ne
    · exact Or.inl e
    · exact Or.inr e
  have v3AB2 : v3 = nA2 ∨ v3 = nB2 := by
    rcases cov2 v3 j32.symm with e | e | e
    · exact absurd e.symm d13
    · exact Or.inl e
    · exact Or.inr e
  have hAB2 : (nA2 = b ∧ nB2 = v3) ∨ (nA2 = v3 ∧ nB2 = b) := by
    rcases bAB2 with e | e <;> rcases v3AB2 with e' | e'
    · exact absurd (e.trans e'.symm) h3.ne
    · exact Or.inl ⟨e.symm, e'.symm⟩
    · exact Or.inr ⟨e'.symm, e.symm⟩
    · exact absurd (e.trans e'.symm) h3.ne
  have cv2 : ∀ y, J.Adj v2 y → y = v1 ∨ y = b ∨ y = v3 := by
    intro y hy
    rcases cov2 y hy with e | e | e
    · exact Or.inl e
    · rcases hAB2 with ⟨a, c⟩ | ⟨a, c⟩
      · exact Or.inr (Or.inl (e.trans a))
      · exact Or.inr (Or.inr (e.trans a))
    · rcases hAB2 with ⟨a, c⟩ | ⟨a, c⟩
      · exact Or.inr (Or.inr (e.trans c))
      · exact Or.inr (Or.inl (e.trans c))
  have c3v2 : ∀ f, f ∈ X → G.Adj f (hd R v2 b) ∨ G.Adj f (hd R v2 v3) := by
    intro f hf
    rcases hAB2 with ⟨a, c⟩ | ⟨a, c⟩ <;> subst a <;> subst c
    · exact S.c3 _ _ _ xA2 xB2 (hd_adj hR hnA2 hnB2 dAB2) hf
    · exact (S.c3 _ _ _ xA2 xB2 (hd_adj hR hnA2 hnB2 dAB2) hf).symm
  have f2X' : hd R v1 v2 ∈ X := by rw [← single_eq hR hy2 s21]; exact f2X
  have T1f : ∀ z, J.Adj v1 z → hd R v1 z ∈ X → z = v2 := by
    intro z hz hX
    by_contra hz2
    have key : ∀ n, (n = b ∨ n = v3) → J.Adj v2 n → G.Adj (hd R v1 z) (hd R v2 n) → False := by
      intro n hn jn h
      rcases meet hR hz jn h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, s, s'⟩ | ⟨e, -⟩
      · exact d12 e
      · rcases hn with rfl | rfl
        · exact h1.ne e.symm
        · exact d13 e
      · exact hz2 e
      · rcases hn with rfl | rfl
        · subst z; exact S.XA _ hX e1'
        · subst z; exact tri_single hR h1 hz h3 sb1 s sb3
      · rcases hn with rfl | rfl
        · exact h1.ne e.symm
        · exact d13 e
    rcases c3v2 _ hX with h | h
    · exact key b (Or.inl rfl) h2.symm h
    · exact key v3 (Or.inr rfl) j32.symm h
  have T1 : TriadX J R X v1 := fun x x' hx hx' hX hX' => (T1f x hx hX).trans (T1f x' hx' hX').symm
  obtain ⟨nX1, nA1, nB1, hnX1, hnA1, hnB1, xX1, xA1, xB1, cov1, dXA1, dXB1, dAB1⟩ := triad_AB S T1
  have e1 : nX1 = v2 := T1f _ hnX1 xX1
  subst nX1
  have nB1b : nB1 ≠ b := by rintro rfl; exact S.AB _ e1' xB1
  have bdeg : ∀ y, J.Adj b y → y = v1 ∨ y = v2 ∨ y = v3 := by
    intro y hy
    by_cases a1 : y = v1
    · exact Or.inl a1
    by_cases a2 : y = v2
    · exact Or.inr (Or.inl a2)
    exact Or.inr (Or.inr (Tb _ _ hy h3 (S.third h1 h2 hy a1 a2 e1A e2B) e3X))
  have allW : ∀ w, w = b ∨ w = v1 ∨ w = v2 ∨ w = v3 := by
    have key := all_in_closed S.conn (S := {v1, v3}) Finset.card_le_two (C := {b, v2}) (b := b)
      (by simp) (by simp [h1.ne, h3.ne]) (by
        intro x hx hxS y hxy hyS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
        rcases hx with rfl | hx
        · rcases bdeg y hxy with e | e | e
          · exact absurd e hyS.1
          · exact Or.inr e
          · exact absurd e hyS.2
        · rw [Set.mem_singleton_iff] at hx; subst hx
          rcases cv2 y hxy with e | e | e
          · exact absurd e hyS.1
          · exact Or.inl e
          · exact absurd e hyS.2)
    intro w
    by_cases hw1 : w = v1
    · exact Or.inr (Or.inl hw1)
    by_cases hw3 : w = v3
    · exact Or.inr (Or.inr (Or.inr hw3))
    rcases key w (by simp [hw1, hw3]) with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
  have eB1 : nB1 = v3 := by
    rcases allW nB1 with e | e | e | e
    · exact absurd e nB1b
    · subst e; exact absurd hnB1 (SimpleGraph.irrefl _)
    · exact absurd e (Ne.symm dXB1)
    · exact e
  subst nB1
  have hK : IsK4Graph J := by
    apply k4_of
    · intro a c
      refine ⟨fun h => h.ne, fun hne => ?_⟩
      rcases allW a with rfl | rfl | rfl | rfl <;> rcases allW c with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm
      | exact h3.symm | exact hy2 | exact hy2.symm | exact hnB1 | exact hnB1.symm | exact j32
      | exact j32.symm
    · exact card4 h1.ne h2.ne h3.ne d12 d13 d23 allW
  refine Or.inl ⟨hK, b, v1, v2, v3, h1.ne, h2.ne, h3.ne, d12, d13, d23, hd R b v1, hd R v1 v2,
    hd R v2 v3, hd R v3 b, single_R hR h1 sb1, single_R hR hy2.symm (lsym hR hy2 s21),
    single_R hR j32.symm (lsym hR j32 s32), single_R hR h3.symm (lsym hR h3 sb3), ?_,
    fun h => S.XA _ h.1 e1A⟩
  have heads : ∀ p q, J.Adj p q → hd R p q ∈ X → hd R p q = hd R v1 v2 ∨ hd R p q = hd R v3 b := by
    intro p q hpq hX
    rcases allW p with rfl | rfl | rfl | rfl
    · have := Tb _ _ hpq h3 hX e3X; subst this
      exact Or.inr (single_eq hR h3 sb3)
    · have := T1f _ hpq hX; subst this; exact Or.inl rfl
    · have := T2 _ _ hpq hy2 hX f2X; subst this
      exact Or.inl (single_eq hR hy2 s21)
    · have := T3 _ _ hpq h3.symm hX x3; subst this; exact Or.inr rfl
  intro x hxV hxX
  obtain ⟨p, q, hpq, hx⟩ := hxV
  have fin : x = hd R v1 v2 ∨ x = hd R v3 b → x = hd R b v1 ∨ x = hd R v1 v2 ∨ x = hd R v2 v3 ∨
      x = hd R v3 b := by
    rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  have hd1 : x = hd R p q → x = hd R b v1 ∨ x = hd R v1 v2 ∨ x = hd R v2 v3 ∨ x = hd R v3 b := by
    intro e; subst e; exact fin (heads p q hpq hxX)
  have hd2 : x = hd R q p → x = hd R b v1 ∨ x = hd R v1 v2 ∨ x = hd R v2 v3 ∨ x = hd R v3 b := by
    intro e; subst e; exact fin (heads q p hpq.symm hxX)
  have r1 : s(p, q) = s(v1, b) ∨ s(p, q) = s(v1, v3) ∨ x = hd R p q ∨ x = hd R q p := by
    rcases S.c3 _ _ _ e1' xB1 (hd_adj hR h1.symm hnB1 h3.ne) hxX with h | h
    · rcases loc hR hpq h1.symm hx h with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · rcases loc hR hpq hnB1 hx h with e | e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have r2 : s(p, q) = s(v2, b) ∨ s(p, q) = s(v2, v3) ∨ x = hd R p q ∨ x = hd R q p := by
    rcases c3v2 _ hxX with h | h
    · rcases loc hR hpq h2.symm hx h with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · rcases loc hR hpq j32.symm hx h with e | e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  rcases r1 with a | a | a | a
  · rcases r2 with c | c | c | c
    · exact absurd (a.symm.trans c) (sne (Or.inl d12) (Or.inl h1.ne.symm))
    · exact absurd (a.symm.trans c) (sne (Or.inl d12) (Or.inl d13))
    · exact hd1 c
    · exact hd2 c
  · rcases r2 with c | c | c | c
    · exact absurd (a.symm.trans c) (sne (Or.inl d12) (Or.inl h1.ne.symm))
    · exact absurd (a.symm.trans c) (sne (Or.inl d12) (Or.inl d13))
    · exact hd1 c
    · exact hd2 c
  · exact hd1 a
  · exact hd2 a
theorem claim6_abs (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) (hlen : 2 ≤ (R b v1).length ∨ 2 ≤ (R b v2).length) :
    HoldsX J R X A B := by
  rcases claim5_abs S h1 h2 h3 d12 d13 d23 e1A e2B with ⟨sb3, Tb⟩ | h
  · by_cases l1 : (R b v1).length = 1 <;> by_cases l2 : (R b v2).length = 1
    · omega
    · exact core6 S h1 h2 h3 d12 d13 d23 e1A e2B l1 l2 sb3 Tb
    · exact HoldsX_swap (core6 S.swap h2 h1 h3 d12.symm d23 d13 e2B e1A l2 l1 sb3 Tb)
    · exact (both_long S h1 h2 d12 e1A e2B l1 l2).elim
  · exact Or.inr (Or.inl h)
end C6
section C7
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Inhabited V]
  {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V}
theorem opt7 (S : Sys G J R X A B) {b v v3 nA nB : W} (hv : J.Adj b v) (h3 : J.Adj b v3)
    (dv3 : v ≠ v3) (sbv : (R b v).length = 1) (sb3 : (R b v3).length = 1)
    (hnA : J.Adj v3 nA) (hnB : J.Adj v3 nB) (xA : hd R v3 nA ∈ A) (xB : hd R v3 nB ∈ B)
    (dAB : nA ≠ nB) {y : W} (hy : J.Adj v y) (hX : hd R v y ∈ X) :
    ((y = nA ∨ y = nB) ∧ (R v y).length = 1 ∧ (R v3 y).length = 1) ∨
      (y = v3 ∧ (v = nA ∨ v = nB) ∧ (R v y).length = 2) := by
  have hR := S.app
  have key : ∀ n, (n = nA ∨ n = nB) → J.Adj v3 n → G.Adj (hd R v y) (hd R v3 n) →
      ((y = nA ∨ y = nB) ∧ (R v y).length = 1 ∧ (R v3 y).length = 1) ∨
        (y = v3 ∧ (v = nA ∨ v = nB) ∧ (R v y).length = 2) := by
    intro n hn jn h
    rcases meet hR hy jn h with e | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, e', s⟩
    · exact absurd e dv3
    · subst n
      exact (tri_single hR hv jn.symm h3 sbv (lsym hR jn s) sb3).elim
    · subst y
      exact (tri_single hR hv hy h3 sbv s sb3).elim
    · subst n; exact Or.inl ⟨hn, s, s'⟩
    · subst n; exact Or.inr ⟨e', hn, s⟩
  rcases S.c3 _ _ _ xA xB (hd_adj hR hnA hnB dAB) hX with h | h
  · exact key nA (Or.inl rfl) hnA h
  · exact key nB (Or.inr rfl) hnB h
theorem c2i (S : Sys G J R X A B) {v v3 nA nB : W} (dv3 : v ≠ v3)
    (hnA : J.Adj v3 nA) (hnB : J.Adj v3 nB) (xA : hd R v3 nA ∈ A) (xB : hd R v3 nB ∈ B)
    (dAB : nA ≠ nB) (jA : J.Adj v nA) (jB : J.Adj v nB) (XA' : hd R v nA ∈ X) (XB' : hd R v nB ∈ X)
    (sA : (R v nA).length = 1) (sB : (R v nB).length = 1) (s3A : (R v3 nA).length = 1)
    (s3B : (R v3 nB).length = 1) : False := by
  have hR := S.app
  refine S.c2 v3 (hd R v3 nA) (hd R v3 nB) (hd R v nB) (hd R v nA) (hd_N hR hnA) (hd_N hR hnB) xA xB
    (hd_app hR jB) (hd_app hR jA) XB' XA' ?_ (hd_adj hR jB jA dAB.symm) ?_ ?_ ?_
  · rw [single_eq hR hnB s3B, single_eq hR jB sB]
    exact hd_adj hR hnB.symm jB.symm dv3.symm
  · rw [single_eq hR hnA s3A, single_eq hR jA sA]
    exact hd_adj hR jA.symm hnA.symm dv3
  · exact nmeet hR hnA jB dv3.symm hnB.ne jA.ne.symm dAB
  · exact nmeet hR hnB jA dv3.symm hnA.ne jB.ne.symm dAB.symm
theorem c2ii (S : Sys G J R X A B) {v v3 n : W} (j : J.Adj v3 v) (jn : J.Adj v3 n) (dvn : v ≠ n)
    (xv : hd R v3 v ∈ A) (xn : hd R v3 n ∈ B) (jvn : J.Adj v n) (Xn : hd R v n ∈ X)
    (X3 : hd R v v3 ∈ X) (sn : (R v n).length = 1) (s3n : (R v3 n).length = 1)
    (L : (R v v3).length = 2) : False := by
  have hR := S.app
  refine S.c2 v3 (hd R v3 v) (hd R v3 n) (hd R v n) (hd R v v3) (hd_N hR j) (hd_N hR jn) xv xn
    (hd_app hR jvn) (hd_app hR j.symm) Xn X3 ?_ (hd_adj hR jvn j.symm jn.ne.symm) ?_ ?_ ?_
  · rw [single_eq hR jn s3n, single_eq hR jvn sn]
    exact hd_adj hR jn.symm jvn.symm j.ne
  · exact (len2_adj hR j.symm L)
  · intro h
    rcases meet hR j jvn h with e | ⟨e, -⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact j.ne e
    · exact jn.ne e
    · rw [lsym hR j.symm L] at s; exact absurd s (by decide)
    · exact dvn e
    · exact jn.ne e
  · intro h
    rcases meet hR jn j.symm h with e | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
    · exact j.ne e
    · rw [L] at s; exact absurd s (by decide)
    · exact dvn e.symm
    · exact jn.ne e.symm
    · exact dvn e.symm
theorem triad7 (S : Sys G J R X A B) {b v v3 nA nB : W} (hv : J.Adj b v) (h3 : J.Adj b v3)
    (dv3 : v ≠ v3) (sbv : (R b v).length = 1) (sb3 : (R b v3).length = 1)
    (hnA : J.Adj v3 nA) (hnB : J.Adj v3 nB) (xA : hd R v3 nA ∈ A) (xB : hd R v3 nB ∈ B)
    (dAB : nA ≠ nB) : TriadX J R X v := by
  intro y y' hy hy' hX hX'
  by_contra hne
  have O := opt7 S hv h3 dv3 sbv sb3 hnA hnB xA xB dAB hy hX
  have O' := opt7 S hv h3 dv3 sbv sb3 hnA hnB xA xB dAB hy' hX'
  have I2 : ∀ y y', J.Adj v y → J.Adj v y' → hd R v y ∈ X → hd R v y' ∈ X → y ≠ y' →
      (y = nA ∨ y = nB) → (R v y).length = 1 → (R v3 y).length = 1 →
      (y' = nA ∨ y' = nB) → (R v y').length = 1 → (R v3 y').length = 1 → False := by
    intro y y' hy hy' hX hX' hne a s s' a' t t'
    rcases a with rfl | rfl <;> rcases a' with rfl | rfl
    · exact hne rfl
    · exact c2i S dv3 hnA hnB xA xB dAB hy hy' hX hX' s t s' t'
    · exact c2i S dv3 hnA hnB xA xB dAB hy' hy hX' hX t s t' s'
    · exact hne rfl
  have I1 : ∀ y y', J.Adj v y → J.Adj v y' → hd R v y ∈ X → hd R v y' ∈ X →
      (y = nA ∨ y = nB) → (R v y).length = 1 → (R v3 y).length = 1 →
      y' = v3 → (v = nA ∨ v = nB) → (R v y').length = 2 → False := by
    intro y y' hy hy' hX hX' a s s' e' b' L
    subst y'
    rcases a with rfl | rfl <;> rcases b' with rfl | rfl
    · exact hy.ne rfl
    · exact c2ii S.swap hy'.symm hnA hy.ne xB xA hy hX hX' s s' L
    · exact c2ii S hy'.symm hnB hy.ne xA xB hy hX hX' s s' L
    · exact hy.ne rfl
  rcases O with ⟨a, s, s'⟩ | ⟨e, b', L⟩ <;> rcases O' with ⟨a', t, t'⟩ | ⟨e', c', L'⟩
  · exact I2 y y' hy hy' hX hX' hne a s s' a' t t'
  · exact I1 y y' hy hy' hX hX' a s s' e' c' L'
  · exact I1 y' y hy' hy hX' hX a' t t' e b' L
  · exact hne (e.trans e'.symm)
theorem det7 (S : Sys G J R X A B) {b v1 v2 v3 nA nB z1 x2 : W} (h1 : J.Adj b v1)
    (h2 : J.Adj b v2) (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3)
    (e1A : hd R b v1 ∈ A) (e2B : hd R b v2 ∈ B) (sb1 : (R b v1).length = 1)
    (sb2 : (R b v2).length = 1) (sb3 : (R b v3).length = 1) (hnA : J.Adj v3 nA)
    (hnB : J.Adj v3 nB) (xA : hd R v3 nA ∈ A) (xB : hd R v3 nB ∈ B) (dAB : nA ≠ nB)
    (jz1 : J.Adj v1 z1) (hz1 : hd R v1 z1 ∈ B) (jx2 : J.Adj v2 x2) (hx2 : hd R v2 x2 ∈ X) :
    x2 = z1 ∧ (R v1 x2).length = 1 ∧ (R v2 x2).length = 1 ∧ (x2 = nA ∨ x2 = nB) ∧
      (R v3 x2).length = 1 := by
  have hR := S.app
  have e1' : hd R v1 b ∈ A := by rw [← single_eq hR h1 sb1]; exact e1A
  have e2' : hd R v2 b ∈ B := by rw [← single_eq hR h2 sb2]; exact e2B
  have bz1 : b ≠ z1 := by rintro rfl; exact S.AB _ e1' hz1
  have O := opt7 S h2 h3 d23 sb2 sb3 hnA hnB xA xB dAB jx2 hx2
  rcases S.c3 _ _ _ e1' hz1 (hd_adj hR h1.symm jz1 bz1) hx2 with h | h
  · exfalso
    rcases meet hR jx2 h1.symm h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact d12 e.symm
    · exact h2.ne e.symm
    · subst x2; exact tri_single hR h1 jx2.symm h2 sb1 (lsym hR jx2 s) sb2
    · subst x2; exact S.XB _ hx2 e2'
    · exact h2.ne e.symm
  · rcases meet hR jx2 jz1 h with e | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s, s'⟩ | ⟨e, e', L⟩
    · exact absurd e.symm d12
    · subst z1; exact (tri_single hR h1 jz1 h2 sb1 s sb2).elim
    · subst x2; exact (tri_single hR h1 jx2.symm h2 sb1 (lsym hR jx2 s) sb2).elim
    · subst z1
      rcases O with ⟨a, s2, s3⟩ | ⟨-, -, L⟩
      · exact ⟨rfl, s', s2, a, s3⟩
      · rw [s] at L; exact absurd L (by decide)
    · subst x2
      rcases O with ⟨-, s2, -⟩ | ⟨e'', -, -⟩
      · rw [s2] at L; exact absurd L (by decide)
      · exact absurd e'' d13
theorem core7 (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) (sb1 : (R b v1).length = 1) (sb2 : (R b v2).length = 1)
    (sb3 : (R b v3).length = 1) (Tb : TriadX J R X b) : K33X J R X A B := by
  have hR := S.app
  have T3 := claim4_abs S h1 h2 h3 d12 d13 d23 e1A e2B
  have e3X : hd R b v3 ∈ X := S.third h1 h2 h3 d13.symm d23.symm e1A e2B
  have x3 : hd R v3 b ∈ X := by rw [← single_eq hR h3 sb3]; exact e3X
  have e1' : hd R v1 b ∈ A := by rw [← single_eq hR h1 sb1]; exact e1A
  have e2' : hd R v2 b ∈ B := by rw [← single_eq hR h2 sb2]; exact e2B
  obtain ⟨nX3, nA3, nB3, hnX3, hnA3, hnB3, xX3, xA3, xB3, cov3, dXA3, dXB3, dAB3⟩ := triad_AB S T3
  have e3 : nX3 = b := T3 _ _ hnX3 h3.symm xX3 x3
  subst nX3
  have T1 := triad7 S h1 h3 d13 sb1 sb3 hnA3 hnB3 xA3 xB3 dAB3
  have T2 := triad7 S h2 h3 d23 sb2 sb3 hnA3 hnB3 xA3 xB3 dAB3
  obtain ⟨x1, nA1, z1, hx1, hnA1, hz1, xX1, xA1, xB1, cov1, dXA1, dXB1, dAB1⟩ := triad_AB S T1
  obtain ⟨x2, z2, nB2, hx2, hz2, hnB2, xX2, xA2, xB2, cov2, dXA2, dXB2, dAB2⟩ := triad_AB S T2
  have eA1 : nA1 = b := by
    rcases cov1 b h1.symm with e | e | e
    · subst x1; exact absurd xX1 (S.XA _ · e1')
    · exact e.symm
    · subst z1; exact absurd xB1 (S.AB _ e1')
  subst nA1
  have eB2 : nB2 = b := by
    rcases cov2 b h2.symm with e | e | e
    · subst x2; exact absurd xX2 (S.XB _ · e2')
    · subst z2; exact absurd xA2 (fun h => S.AB _ h e2')
    · exact e.symm
  subst nB2
  obtain ⟨D2a, s1x2, s2x2, m2, s3x2⟩ :=
    det7 S h1 h2 h3 d12 d13 d23 e1A e2B sb1 sb2 sb3 hnA3 hnB3 xA3 xB3 dAB3 hz1 xB1 hx2 xX2
  obtain ⟨D1a, s2x1, s1x1, m1, s3x1⟩ :=
    det7 S.swap h2 h1 h3 d12.symm d23 d13 e2B e1A sb2 sb1 sb3 hnB3 hnA3 xB3 xA3 dAB3.symm hz2 xA2
      hx1 xX1
  subst z1
  subst z2
  have j3x1 : J.Adj v3 x1 := by rcases m1 with rfl | rfl <;> assumption
  have j3x2 : J.Adj v3 x2 := by rcases m2 with rfl | rfl <;> assumption
  have bx1 : b ≠ x1 := by rcases m1 with rfl | rfl <;> assumption
  have bx2 : b ≠ x2 := by rcases m2 with rfl | rfl <;> assumption
  have x12 : x1 ≠ x2 := by
    intro e
    subst x2
    refine S.c2 b (hd R b v1) (hd R b v2) (hd R v2 x1) (hd R v1 x1) (hd_N hR h1) (hd_N hR h2) e1A e2B
      (hd_app hR hz2) (hd_app hR hx1) xX2 xX1 ?_ ?_ ?_ ?_ ?_
    · rw [single_eq hR h2 sb2]; exact hd_adj hR h2.symm hz2 bx1
    · rw [single_eq hR hz2 s2x1, single_eq hR hx1 s1x1]
      exact hd_adj hR hz2.symm hx1.symm d12.symm
    · rw [single_eq hR h1 sb1]; exact hd_adj hR hx1 h1.symm bx1.symm
    · exact nmeet hR h1 hz2 h2.ne bx1 d12 hx1.ne
    · exact nmeet hR h2 hx1 h1.ne bx1 d12.symm hz2.ne
  have c31 : hd R x1 v3 ∈ B := by
    rcases S.satB x1 v2 v3 hz2.symm j3x1.symm d23 with (h | h) | (h | h)
    · rw [← single_eq hR hz2 s2x1] at h; exact absurd h (S.XA _ · xA2)
    · rw [← single_eq hR hz2 s2x1] at h; exact absurd h (S.AB _ xA2)
    · rw [← single_eq hR j3x1 s3x1] at h
      exact absurd (T3 _ _ j3x1 h3.symm h x3) bx1.symm
    · exact h
  have c32 : hd R x2 v3 ∈ A := by
    rcases S.satA x2 v1 v3 hz1.symm j3x2.symm d13 with (h | h) | (h | h)
    · rw [← single_eq hR hz1 s1x2] at h; exact absurd h (S.XB _ · xB1)
    · rw [← single_eq hR hz1 s1x2] at h; exact absurd h (fun h' => S.AB _ h' xB1)
    · rw [← single_eq hR j3x2 s3x2] at h
      exact absurd (T3 _ _ j3x2 h3.symm h x3) bx2.symm
    · exact h
  have cb : ∀ y, J.Adj b y → y = v1 ∨ y = v2 ∨ y = v3 := by
    intro y hy
    by_cases a1 : y = v1
    · exact Or.inl a1
    by_cases a2 : y = v2
    · exact Or.inr (Or.inl a2)
    exact Or.inr (Or.inr (Tb _ _ hy h3 (S.third h1 h2 hy a1 a2 e1A e2B) e3X))
  have c3' : ∀ y, J.Adj v3 y → y = b ∨ y = x1 ∨ y = x2 := by
    intro y hy
    rcases cov3 y hy with e | e | e
    · exact Or.inl e
    · subst y
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;>
      first
      | exact Or.inr (Or.inl e1.symm) | exact Or.inr (Or.inr e2.symm)
      | exact absurd (e1.trans e2.symm) x12
    · subst y
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;>
      first
      | exact Or.inr (Or.inl e1.symm) | exact Or.inr (Or.inr e2.symm)
      | exact absurd (e1.trans e2.symm) x12
  have allW : ∀ w, w = b ∨ w = v1 ∨ w = v2 ∨ w = v3 ∨ w = x1 ∨ w = x2 := by
    have key := all_in_closed S.conn (S := {x1, x2}) Finset.card_le_two (C := {b, v1, v2, v3})
      (b := b) (by simp) (by simp [bx1, bx2]) (by
        intro x hx hxS y hxy hyS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · rcases cb y hxy with e | e | e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr e))
        · rcases cov1 y hxy with e | e | e
          · exact absurd e hyS.1
          · exact Or.inl e
          · exact absurd e hyS.2
        · rcases cov2 y hxy with e | e | e
          · exact absurd e hyS.2
          · exact absurd e hyS.1
          · exact Or.inl e
        · rcases c3' y hxy with e | e | e
          · exact Or.inl e
          · exact absurd e hyS.1
          · exact absurd e hyS.2)
    intro w
    by_cases a1 : w = x1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a1))))
    by_cases a2 : w = x2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr a2))))
    have := key w (by simp [a1, a2])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  have nbx1 : ¬ J.Adj b x1 := by
    intro h
    rcases cb x1 h with e | e | e
    · exact hx1.ne e.symm
    · exact hz2.ne e.symm
    · exact j3x1.ne e.symm
  have nbx2 : ¬ J.Adj b x2 := by
    intro h
    rcases cb x2 h with e | e | e
    · exact hz1.ne e.symm
    · exact hx2.ne e.symm
    · exact j3x2.ne e.symm
  have n12 : ¬ J.Adj v1 v2 := by
    intro h
    rcases cov1 v2 h with e | e | e
    · exact hz2.ne e
    · exact h2.ne e.symm
    · exact hx2.ne e
  have n13 : ¬ J.Adj v1 v3 := by
    intro h
    rcases cov1 v3 h with e | e | e
    · exact j3x1.ne e
    · exact h3.ne e.symm
    · exact j3x2.ne e
  have n23 : ¬ J.Adj v2 v3 := by
    intro h
    rcases cov2 v3 h with e | e | e
    · exact j3x2.ne e
    · exact j3x1.ne e
    · exact h3.ne e.symm
  have nx12 : ¬ J.Adj x1 x2 := by
    intro h
    have hX : hd R x1 x2 ∈ X := by
      rcases S.three_X hz2.symm j3x1.symm h d23 hx2.ne j3x2.ne with h' | h' | h'
      · rw [← single_eq hR hz2 s2x1] at h'; exact absurd h' (S.XA _ · xA2)
      · exact absurd h' (S.XB _ · c31)
      · exact h'
    rcases meet_e S h1 h2 d12 e1A e2B h hX with h' | h'
    · exact nmeet hR h h1 bx1.symm hx1.ne.symm bx2.symm hz1.ne.symm h'
    · exact nmeet hR h h2 bx1.symm hz2.ne.symm bx2.symm hx2.ne.symm h'
  let φ : Fin 3 ⊕ Fin 3 → W := Sum.elim ![b, x1, x2] ![v3, v1, v2]
  have dd := And.intro bx1 (And.intro bx2 (And.intro x12 (And.intro d12 (And.intro d13 d23))))
  refine ⟨φ, ⟨?_, ?_⟩, ?_, fun i j => hd R (φ (Sum.inl i)) (φ (Sum.inr j)), ?_, ?_⟩
  · intro a c hac
    rcases a with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [φ] at hac ⊢ <;>
      first
      | exact bx1 hac | exact bx2 hac | exact x12 hac | exact d12 hac | exact d13 hac
      | exact d23 hac | exact bx1 hac.symm | exact bx2 hac.symm | exact x12 hac.symm
      | exact d12 hac.symm | exact d13 hac.symm | exact d23 hac.symm
      | exact h3.ne hac | exact h1.ne hac | exact h2.ne hac | exact h3.ne hac.symm
      | exact h1.ne hac.symm | exact h2.ne hac.symm
      | exact j3x1.ne hac.symm | exact hx1.ne hac.symm | exact hz2.ne hac.symm
      | exact j3x1.ne hac | exact hx1.ne hac | exact hz2.ne hac
      | exact j3x2.ne hac.symm | exact hz1.ne hac.symm | exact hx2.ne hac.symm
      | exact j3x2.ne hac | exact hz1.ne hac | exact hx2.ne hac
  · intro w
    rcases allW w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inr 1, rfl⟩
    · exact ⟨Sum.inr 2, rfl⟩
    · exact ⟨Sum.inr 0, rfl⟩
    · exact ⟨Sum.inl 1, rfl⟩
    · exact ⟨Sum.inl 2, rfl⟩
  · intro a c
    rcases a with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [φ] <;>
      first
      | exact h3 | exact h1 | exact h2 | exact h3.symm | exact h1.symm | exact h2.symm
      | exact j3x1.symm | exact hx1.symm | exact hz2.symm | exact j3x1 | exact hx1 | exact hz2
      | exact j3x2.symm | exact hz1.symm | exact hx2.symm | exact j3x2 | exact hz1 | exact hx2
      | exact nbx1 | exact nbx2 | exact nx12 | exact n12 | exact n13 | exact n23
      | exact fun h => nbx1 h.symm | exact fun h => nbx2 h.symm | exact fun h => nx12 h.symm
      | exact fun h => n12 h.symm | exact fun h => n13 h.symm | exact fun h => n23 h.symm
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [φ] <;> simp <;>
      first
      | exact single_R hR h3 sb3 | exact single_R hR h1 sb1 | exact single_R hR h2 sb2
      | exact single_R hR j3x1.symm (lsym hR j3x1 s3x1)
      | exact single_R hR hx1.symm (lsym hR hx1 s1x1)
      | exact single_R hR hz2.symm (lsym hR hz2 s2x1)
      | exact single_R hR j3x2.symm (lsym hR j3x2 s3x2)
      | exact single_R hR hz1.symm (lsym hR hz1 s1x2)
      | exact single_R hR hx2.symm (lsym hR hx2 s2x2)
  · have i11 : hd R x1 v1 ∈ X := by rw [← single_eq hR hx1 s1x1]; exact xX1
    have i12 : hd R x1 v2 ∈ A := by rw [← single_eq hR hz2 s2x1]; exact xA2
    have i22 : hd R x2 v2 ∈ X := by rw [← single_eq hR hx2 s2x2]; exact xX2
    have i21 : hd R x2 v1 ∈ B := by rw [← single_eq hR hz1 s1x2]; exact xB1
    intro i
    fin_cases i <;> simp only [φ] <;> simp
    · exact ⟨e3X, e1A, e2B⟩
    · exact ⟨i11, i12, c31⟩
    · exact ⟨i22, c32, i21⟩
theorem claim7_abs (S : Sys G J R X A B) {b v1 v2 v3 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (h3 : J.Adj b v3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d23 : v2 ≠ v3) (e1A : hd R b v1 ∈ A)
    (e2B : hd R b v2 ∈ B) (sb1 : (R b v1).length = 1) (sb2 : (R b v2).length = 1)
    (sb3 : (R b v3).length = 1) : HoldsX J R X A B := by
  rcases claim5_abs S h1 h2 h3 d12 d13 d23 e1A e2B with ⟨-, Tb⟩ | h
  · exact Or.inr (Or.inr (core7 S h1 h2 h3 d12 d13 d23 e1A e2B sb1 sb2 sb3 Tb))
  · exact Or.inr (Or.inl h)
theorem mainS (S : Sys G J R X A B) {b v1 v2 : W} (h1 : J.Adj b v1) (h2 : J.Adj b v2)
    (d12 : v1 ≠ v2) (e1A : hd R b v1 ∈ A) (e2B : hd R b v2 ∈ B) : HoldsX J R X A B := by
  have hR := S.app
  obtain ⟨v3, h3, d31, d32⟩ := three_nbrs S.conn b v1 v2 h1.ne.symm h2.ne.symm
  by_cases l1 : (R b v1).length = 1 <;> by_cases l2 : (R b v2).length = 1
  · have := List.length_pos_iff.mpr (rung_ne hR h3)
    by_cases l3 : (R b v3).length = 1
    · exact claim7_abs S h1 h2 h3 d12 d31.symm d32.symm e1A e2B l1 l2 l3
    · rcases claim5_abs S h1 h2 h3 d12 d31.symm d32.symm e1A e2B with h | h
      · exact absurd h.1 l3
      · exact Or.inr (Or.inl h)
  · have := List.length_pos_iff.mpr (rung_ne hR h2)
    exact claim6_abs S h1 h2 h3 d12 d31.symm d32.symm e1A e2B (Or.inr (by omega))
  · have := List.length_pos_iff.mpr (rung_ne hR h1)
    exact claim6_abs S h1 h2 h3 d12 d31.symm d32.symm e1A e2B (Or.inl (by omega))
  · have := List.length_pos_iff.mpr (rung_ne hR h1)
    exact claim6_abs S h1 h2 h3 d12 d31.symm d32.symm e1A e2B (Or.inl (by omega))
end C7
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
namespace SPGT.S61L
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem tail_XA {V : Type*} {G : SimpleGraph V} {Q : List V} {x : V}
    (h : IsCompleteTo G x {y | y ∈ Q.tail}) : x ∈ Ycomp G Q ∨ x ∈ Xone G Q := by
  by_cases hc : IsCompleteTo G x {y | y ∈ Q}
  · exact Or.inl hc
  · exact Or.inr ⟨h, hc⟩
theorem drop_XB {V : Type*} {G : SimpleGraph V} {Q : List V} {x : V}
    (h : IsCompleteTo G x {y | y ∈ Q.dropLast}) : x ∈ Ycomp G Q ∨ x ∈ Xtwo G Q := by
  by_cases hc : IsCompleteTo G x {y | y ∈ Q}
  · exact Or.inl hc
  · exact Or.inr ⟨h, hc⟩
theorem sysOf {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Inhabited V]
    {G : SimpleGraph V} {J : SimpleGraph W} {R : W → W → List V} {Q : List V}
    (hS : Setting G J R Q) (hodd : Odd (Q.length - 1)) :
    Sys G J R (Ycomp G Q) (Xone G Q) (Xtwo G Q) where
  app := hS.2.2.1
  conn := hS.2.1
  satA := by
    intro u v w huv huw hvw
    have hR := hS.2.2.1
    by_contra hno
    push Not at hno
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hno
    apply hvw
    apply sat_use hR hS.2.2.2.2.2.2.2.1 huv huw (hd_head hR huv) (hd_head hR huw)
    · intro h; rcases tail_XA h with h | h
      · exact a1 h
      · exact a2 h
    · intro h; rcases tail_XA h with h | h
      · exact b1 h
      · exact b2 h
  satB := by
    intro u v w huv huw hvw
    have hR := hS.2.2.1
    by_contra hno
    push Not at hno
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hno
    apply hvw
    apply sat_use hR hS.2.2.2.2.2.2.2.2 huv huw (hd_head hR huv) (hd_head hR huw)
    · intro h; rcases drop_XB h with h | h
      · exact a1 h
      · exact a2 h
    · intro h; rcases drop_XB h with h | h
      · exact b1 h
      · exact b2 h
  XA := fun z hz h => h.2 hz
  XB := fun z hz h => h.2 hz
  AB := fun z ha hb => xone_ne_xtwo hS.2.2.2.1 hS.2.2.2.2.1 ha hb rfl
  c3 := fun a b f ha hb hab hf => claim3_proof G J R Q hS hodd a b f ha hb hab hf
  c2 := fun u h1 h2 h3 h4 n1 n2 a1 b2 m3 m4 x3 x4 a23 a34 a41 n13 n24 =>
    claim2_proof G J R Q hS hodd u h1 h2 h3 h4 n1 n2 a1 b2 m3 m4 x3 x4 a23 a34 a41 n13 n24
theorem odd_main {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Q : List V)
    (hS : Setting G J R Q) (hodd : Odd (Q.length - 1)) : Holds G J R Q := by
  have hQ2 : 2 ≤ Q.length := hS.2.2.2.2.1
  haveI : Inhabited V := ⟨Q[0]'(by omega)⟩
  have S := sysOf hS hodd
  have hR := hS.2.2.1
  have hns := hS.2.2.2.2.2.2.1
  unfold Saturates at hns
  push Not at hns
  obtain ⟨u, v, w, huv, huw, hv, hw, hvw⟩ := hns
  have nX : ∀ y, J.Adj u y → ¬ (appN J R u ∩ appS R u y ⊆ Ycomp G Q) → hd R u y ∉ Ycomp G Q := by
    intro y hy hn hX
    apply hn
    rintro z ⟨hzN, hzS⟩
    have := (memN hR hy hzS).1 hzN
    rw [hd_head hR hy] at this
    rw [← Option.some_inj.1 this]; exact hX
  have xv := nX v huv hv
  have xw := nX w huw hw
  have sA := S.satA u v w huv huw hvw
  have sB := S.satB u v w huv huw hvw
  simp only [xv, xw, false_or] at sA sB
  show HoldsX J R (Ycomp G Q) (Xone G Q) (Xtwo G Q)
  rcases sA with hA | hA
  · rcases sB with hB | hB
    · exact absurd hB (S.AB _ hA)
    · exact mainS S huv huw hvw hA hB
  · rcases sB with hB | hB
    · exact mainS S huw huv hvw.symm hA hB
    · exact absurd hB (S.AB _ hA)
end SPGT.S61L
namespace SPGT.S61L
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section CL
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {R : W → W → List V} {Q : List V}
theorem start_data [Inhabited V] (hS : Setting G J R Q) {b v₁ v₂ v₃ : W}
    (hst : Start G J R Q b v₁ v₂ v₃) :
    J.Adj b v₁ ∧ J.Adj b v₂ ∧ J.Adj b v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      hd R b v₁ ∈ Xone G Q ∧ hd R b v₂ ∈ Xtwo G Q := by
  have hR := hS.2.2.1
  obtain ⟨h1, h2, h3, d12, d13, d23, ⟨e, he, eX⟩, ⟨e', he', eX'⟩⟩ := hst
  refine ⟨h1, h2, h3, d12, d13, d23, ?_, ?_⟩
  · rw [hd_head hR h1] at he; rw [Option.some_inj.1 he]; exact eX
  · rw [hd_head hR h2] at he'; rw [Option.some_inj.1 he']; exact eX'
theorem triad_conv [Inhabited V] (hS : Setting G J R Q) {u : W}
    (T : TriadX J R (Ycomp G Q) u) : IsTriad G J R Q u := by
  have hR := hS.2.2.1
  rintro e ⟨y, hy, he⟩ e' ⟨y', hy', he'⟩ hX hX'
  rw [hd_head hR hy] at he; rw [hd_head hR hy'] at he'
  obtain rfl := Option.some_inj.1 he
  obtain rfl := Option.some_inj.1 he'
  rw [T y y' hy hy' hX hX']
theorem inh_of (hS : Setting G J R Q) : Nonempty V :=
  ⟨Q[0]'(by have := hS.2.2.2.2.1; omega)⟩
theorem claim4_main (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Q : List V)
    (hS : Setting G J R Q) (hodd : Odd (Q.length - 1)) (b v₁ v₂ v₃ : W)
    (hst : Start G J R Q b v₁ v₂ v₃) : IsTriad G J R Q v₃ := by
  have : Inhabited V := ⟨Classical.choice (inh_of hS)⟩
  obtain ⟨h1, h2, h3, d12, d13, d23, e1, e2⟩ := start_data hS hst
  exact triad_conv hS (claim4_abs (sysOf hS hodd) h1 h2 h3 d12 d13 d23 e1 e2)
theorem claim5_main (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Q : List V)
    (hS : Setting G J R Q) (hodd : Odd (Q.length - 1)) (b v₁ v₂ v₃ : W)
    (hst : Start G J R Q b v₁ v₂ v₃) :
    ((R b v₃).length = 1 ∧ IsTriad G J R Q b) ∨ (IsK4Graph J ∧ (appVerts J R).ncard = 8) := by
  have : Inhabited V := ⟨Classical.choice (inh_of hS)⟩
  obtain ⟨h1, h2, h3, d12, d13, d23, e1, e2⟩ := start_data hS hst
  rcases claim5_abs (sysOf hS hodd) h1 h2 h3 d12 d13 d23 e1 e2 with ⟨s, T⟩ | h
  · exact Or.inl ⟨s, triad_conv hS T⟩
  · exact Or.inr h
theorem claim6_main (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Q : List V)
    (hS : Setting G J R Q) (hodd : Odd (Q.length - 1)) (b v₁ v₂ v₃ : W)
    (hst : Start G J R Q b v₁ v₂ v₃)
    (hlen : 2 ≤ (R b v₁).length ∨ 2 ≤ (R b v₂).length) : Holds G J R Q := by
  have : Inhabited V := ⟨Classical.choice (inh_of hS)⟩
  obtain ⟨h1, h2, h3, d12, d13, d23, e1, e2⟩ := start_data hS hst
  exact claim6_abs (sysOf hS hodd) h1 h2 h3 d12 d13 d23 e1 e2 hlen
theorem claim7_main (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Q : List V)
    (hS : Setting G J R Q) (hodd : Odd (Q.length - 1)) (b v₁ v₂ v₃ : W)
    (hst : Start G J R Q b v₁ v₂ v₃)
    (l₁ : (R b v₁).length = 1) (l₂ : (R b v₂).length = 1) (l₃ : (R b v₃).length = 1) :
    Holds G J R Q := by
  have : Inhabited V := ⟨Classical.choice (inh_of hS)⟩
  obtain ⟨h1, h2, h3, d12, d13, d23, e1, e2⟩ := start_data hS hst
  exact claim7_abs (sysOf hS hodd) h1 h2 h3 d12 d13 d23 e1 e2 l₁ l₂ l₃
end CL
end SPGT.S61L
open StrongPerfectGraph.Main SPGT SPGT.S61
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (b v₁ v₂ v₃ : W) (hst : Start G J R Q b v₁ v₂ v₃)
    (l₁ : (R b v₁).length = 1) (l₂ : (R b v₂).length = 1) (l₃ : (R b v₃).length = 1) :
    Holds G J R Q :=
  SPGT.S61L.claim7_main G J R Q hS hodd b v₁ v₂ v₃ hst l₁ l₂ l₃
