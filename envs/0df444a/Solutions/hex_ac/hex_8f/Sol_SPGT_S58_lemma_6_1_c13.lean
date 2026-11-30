-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_c13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:38.97495+00:00
-- url     : https://prove2.me/submissions/89b75272-0a08-4c54-b382-9c449f3dba35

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
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Theorems.hex_49.hex_b6.Thm_SPGT_S58_lemma_6_1_c10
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
open StrongPerfectGraph.Main SPGT SPGT.S61 SPGT.S61L
namespace SPGT.S61J
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section G0
variable {V : Type*} {G : SimpleGraph V}
def EA (G : SimpleGraph V) (f x : V) : Prop := f = x ∨ G.Adj f x
theorem tpmk {P P' : List V} (hne : ∀ p ∈ P, ∀ q ∈ P', p ≠ q)
    (hadj : ∀ p ∈ P, ∀ q ∈ P', G.Adj p q → P.head? = some p ∧ P'.head? = some q)
    (hh : ∀ p q, P.head? = some p → P'.head? = some q → G.Adj p q) :
    SPGT.S61f.TrackPair G P P' := by
  intro p hp q hq
  refine ⟨hne p hp q hq, hadj p hp q hq, fun h => hh p q h.1 h.2⟩
theorem c10w {A Xs : Set V} (h9 : SPGT.S61f.PenultProp G A Xs) {L1 L2 L3 : List V} {a1 a2 a3 : V}
    (hh1 : L1.head? = some a1) (hh2 : L2.head? = some a2) (hh3 : L3.head? = some a3)
    (ip1 : IsInducedPath G L1) (ip2 : IsInducedPath G L2) (ip3 : IsInducedPath G L3)
    (hA1 : ∀ x ∈ L1, x ∈ A) (hA2 : ∀ x ∈ L2, x ∈ A) (hA3 : ∀ x ∈ L3, x ∈ A)
    (hX1 : ∃ x ∈ L1, x ∈ Xs) (hX2 : ∃ x ∈ L2, x ∈ Xs) (hX3 : ∃ x ∈ L3, x ∈ Xs)
    (t12 : SPGT.S61f.TrackPair G L1 L2) (t13 : SPGT.S61f.TrackPair G L1 L3)
    (t23 : SPGT.S61f.TrackPair G L2 L3) :
    (a1 ∈ Xs ∧ a2 ∈ Xs) ∨ (a1 ∈ Xs ∧ a3 ∈ Xs) ∨ (a2 ∈ Xs ∧ a3 ∈ Xs) := by
  rcases L1 with _ | ⟨b1, P1⟩
  · simp at hh1
  rcases L2 with _ | ⟨b2, P2⟩
  · simp at hh2
  rcases L3 with _ | ⟨b3, P3⟩
  · simp at hh3
  simp only [List.head?_cons, Option.some.injEq] at hh1 hh2 hh3
  subst hh1; subst hh2; subst hh3
  exact SPGT.S58.lemma_6_1_c10 G A Xs h9 _ _ _ P1 P2 P3 ip1 ip2 ip3 hA1 hA2 hA3 hX1 hX2 hX3
    t12 t13 t23
theorem pen_get {P : List V} {f : V}
    (h : (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x))
    (h2 : 2 ≤ P.length) :
    (EA G f (P[0]'(by omega)) ∧ EA G f (P[1]'(by omega))) ∨
      (EA G f (P[P.length - 1]'(by omega)) ∧ EA G f (P[P.length - 2]'(by omega))) := by
  rcases h with h | h
  · left
    constructor
    · apply h; rw [List.mem_take_iff_getElem]; exact ⟨0, by simp; omega, rfl⟩
    · apply h; rw [List.mem_take_iff_getElem]; exact ⟨1, by simp; omega, rfl⟩
  · right
    constructor
    · apply h; rw [List.mem_take_iff_getElem]
      refine ⟨0, by simp; omega, ?_⟩
      rw [List.getElem_reverse]; congr 1
    · apply h; rw [List.mem_take_iff_getElem]
      refine ⟨1, by simp; omega, ?_⟩
      rw [List.getElem_reverse]; congr 1
theorem ext_get {L : List V} {a z : V} (hL : L ≠ []) :
    (a :: (L ++ [z]))[0]'(by simp) = a ∧
    (a :: (L ++ [z]))[1]'(by simp) = L[0]'(List.length_pos_iff.mpr hL) ∧
    (a :: (L ++ [z]))[(a :: (L ++ [z])).length - 1]'(by simp) = z ∧
    (a :: (L ++ [z]))[(a :: (L ++ [z])).length - 2]'(by simp) = L[L.length - 1]'(by
      have := List.length_pos_iff.mpr hL; omega) := by
  have hp := List.length_pos_iff.mpr hL
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [List.getElem_append_left hp]
  · simp
  · have e : (a :: (L ++ [z])).length - 2 = (L.length - 1) + 1 := by simp; omega
    simp only [e, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega)]
theorem ext_interior {L : List V} {a z : V} : (a :: (L ++ [z])).tail.dropLast = L := by
  simp
theorem take_not_last {l : List V} (hnd : l.Nodup) {n : ℕ} (hn : n < l.length) {p : V}
    (hp : p ∈ l.take n) : l.getLast? ≠ some p := by
  intro hl
  rw [List.mem_take_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
  have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp hl)
  simp at hi
  omega
theorem take_head {l : List V} {n : ℕ} (hn : 0 < n) : (l.take n).head? = l.head? := by
  rcases l with _ | ⟨x, t⟩
  · simp
  · rcases n with _ | n
    · omega
    · simp
end G0
section H
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} [Inhabited V]
theorem hd_eq (hR : IsAppearance J G R) {u x w y : W} (hux : J.Adj u x) (hwy : J.Adj w y)
    (h : hd R u x = hd R w y) : (u = w ∧ x = y) ∨ (u = y ∧ x = w ∧ (R u x).length = 1) := by
  have m1 := hd_mem hR hux
  have m2 := hd_mem hR hwy
  rw [← h] at m2
  rcases sym2_cases (same_edge hR hux hwy m1 m2) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨e1, e2⟩
  · subst e1; subst e2
    refine Or.inr ⟨rfl, rfl, ?_⟩
    have hl := hd_last hR hux
    rw [← h] at hl
    rw [single_of_head_last (rung_ip hR hux).2.1 (hd_head hR hux) hl]; rfl
theorem inc (hR : IsAppearance J G R) {a b t : W} (hab : J.Adj a b) {p : V} (hp : p ∈ R a b)
    (ht : p ∈ appN J R t) : (t = a ∧ p = hd R a b) ∨ (t = b ∧ p = hd R b a) := by
  rcases appN_end hR hab hp ht with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    have := (memN hR hab hp).1 ht
    rw [hd_head hR hab] at this; exact (Option.some_inj.1 this).symm
  · right; refine ⟨rfl, ?_⟩
    have := (memN' hR hab hp).1 ht
    rw [hd_last hR hab] at this; exact (Option.some_inj.1 this).symm
theorem hd_N' (hR : IsAppearance J G R) {u v t : W} (h : J.Adj u v) (ht : hd R u v ∈ appN J R t) :
    t = u ∨ (t = v ∧ (R u v).length = 1) := by
  rcases inc hR h (hd_mem hR h) ht with ⟨e, -⟩ | ⟨e, he⟩
  · exact Or.inl e
  · right; refine ⟨e, ?_⟩
    have hl := hd_last hR h
    rw [← he] at hl
    rw [single_of_head_last (rung_ip hR h).2.1 (hd_head hR h) hl]; rfl
theorem get0 (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R u v)[0]'(List.length_pos_iff.mpr (rung_ne hR h)) = hd R u v := by
  have := hd_head hR h
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_iff.mpr (rung_ne hR h))]
    at this
  exact Option.some_inj.1 this
theorem getL (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R u v)[(R u v).length - 1]'(by have := List.length_pos_iff.mpr (rung_ne hR h); omega) =
      hd R v u := by
  have := hd_last hR h
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem
    (by have := List.length_pos_iff.mpr (rung_ne hR h); omega)] at this
  exact Option.some_inj.1 this
theorem ext_path' (hR : IsAppearance J G R) {u v x y : W} (huv : J.Adj u v) (hux : J.Adj u x)
    (hvy : J.Adj v y) (hxv : x ≠ v) (hyu : y ≠ u) (hxy : x ≠ y) :
    IsInducedPath G (hd R u x :: (R u v ++ [hd R v y])) := by
  set e1 := hd R u x
  set e2 := hd R v y
  have m1 : e1 ∈ R u x := hd_mem hR hux
  have m2 : e2 ∈ R v y := hd_mem hR hvy
  have h1 : (R u x).head? = some e1 := hd_head hR hux
  have h2 : (R v y).head? = some e2 := hd_head hR hvy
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
theorem ip_K2 (hR : IsAppearance J G R) {u x y : W} (hux : J.Adj u x) (hxy : J.Adj x y)
    (hyu : y ≠ u) {n : ℕ} (hn : 0 < n) : IsInducedPath G (R u x ++ (R x y).take n) := by
  refine ip_append (rung_ip hR hux) (ip_take (rung_ip hR hxy) hn) ?_ ?_
  · intro p hp hq
    exact ne_of_rungs hR hux hxy (sne (Or.inl hux.ne) (Or.inl hyu.symm)) hp
      (List.mem_of_mem_take hq) rfl
  · intro p hp q hq
    have hp' : p ∈ R x u := (mem_rev hR hux).2 hp
    rw [hR.2.2.2.1 x u y hux.symm hxy hyu.symm p hp' q (List.mem_of_mem_take hq), rev hR hux,
      List.head?_reverse, take_head hn]
end H
structure Ctx {W V : Type*} [Fintype W] [Inhabited V] (G : SimpleGraph V) (J : SimpleGraph W)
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
  c8 : ∀ a b, a ∈ appVerts J R → b ∈ appVerts J R → a ∈ A → b ∈ B → G.Adj a b
  p9X : SPGT.S61f.PenultProp G (appVerts J R) X
  p9A : SPGT.S61f.PenultProp G (appVerts J R) (X ∪ A)
  p9B : SPGT.S61f.PenultProp G (appVerts J R) (X ∪ B)
section C
variable {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] {J : SimpleGraph W}
  {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V}
theorem Ctx.swap (S : Ctx G J R X A B) : Ctx G J R X B A where
  app := S.app
  conn := S.conn
  satA := S.satB
  satB := S.satA
  XA := S.XB
  XB := S.XA
  AB := fun z hz hz' => S.AB z hz' hz
  c8 := fun a b ha hb haA hbB => (S.c8 b a hb ha hbB haA).symm
  p9X := S.p9X
  p9A := S.p9B
  p9B := S.p9A
theorem Ctx.third (S : Ctx G J R X A B) {u a b c : W} (hua : J.Adj u a) (hub : J.Adj u b)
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
theorem Ctx.noB_X (S : Ctx G J R X A B) {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w)
    (hvw : v ≠ w) (hB : ∀ y, J.Adj u y → hd R u y ∉ B) : hd R u v ∈ X ∨ hd R u w ∈ X := by
  rcases S.satB u v w huv huw hvw with (h | h) | (h | h)
  · exact Or.inl h
  · exact absurd h (hB v huv)
  · exact Or.inr h
  · exact absurd h (hB w huw)
theorem Ctx.app_hd (S : Ctx G J R X A B) {u v : W} (h : J.Adj u v) : hd R u v ∈ appVerts J R :=
  hd_app S.app h
end C
end SPGT.S61J
open StrongPerfectGraph.Main SPGT SPGT.S61 SPGT.S61L
namespace SPGT.S61J
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section T
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem tp_symm {P P' : List V} (h : SPGT.S61f.TrackPair G P P') :
    SPGT.S61f.TrackPair G P' P := by
  intro z hz x hx
  obtain ⟨hne, hiff⟩ := h x hx z hz
  refine ⟨hne.symm, ?_⟩
  rw [G.adj_comm, hiff]; tauto
theorem head_app {L M : List V} (hL : L ≠ []) : (L ++ M).head? = L.head? := by
  rcases L with _ | ⟨a, t⟩
  · exact absurd rfl hL
  · rfl
theorem tp_app {L M N : List V} (hL : L ≠ []) (h : SPGT.S61f.TrackPair G L N)
    (hM : ∀ p ∈ M, ∀ q ∈ N, p ≠ q ∧ ¬ G.Adj p q)
    (hh : ∀ p q, L.head? = some p → N.head? = some q → G.Adj p q) :
    SPGT.S61f.TrackPair G (L ++ M) N := by
  intro p hp q hq
  rw [head_app hL]
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp q hq
  · obtain ⟨hne, hna⟩ := hM p hp q hq
    refine ⟨hne, ?_⟩
    constructor
    · intro ha; exact absurd ha hna
    · rintro ⟨h1, h2⟩; exact absurd (hh p q h1 h2) hna
theorem tp_star (hR : IsAppearance J G R) {u x y : W} (hux : J.Adj u x) (huy : J.Adj u y)
    (hxy : x ≠ y) {P P' : List V} (hP : ∀ p ∈ P, p ∈ R u x) (hP' : ∀ q ∈ P', q ∈ R u y)
    (hPh : P.head? = (R u x).head?) (hPh' : P'.head? = (R u y).head?) :
    SPGT.S61f.TrackPair G P P' := by
  intro p hp q hq
  have hne : s(u, x) ≠ s(u, y) := sne (Or.inr hxy) (Or.inl huy.ne)
  refine ⟨ne_of_rungs hR hux huy hne (hP p hp) (hP' q hq), ?_⟩
  rw [hPh, hPh']
  exact hR.2.2.2.1 u x y hux huy hxy p (hP p hp) q (hP' q hq)
theorem dis (hR : IsAppearance J G R) {a c d e : W} (hac : J.Adj a c) (hde : J.Adj d e)
    (h1 : a ≠ d) (h2 : a ≠ e) (h3 : c ≠ d) (h4 : c ≠ e) {p q : V} (hp : p ∈ R a c)
    (hq : q ∈ R d e) : p ≠ q ∧ ¬ G.Adj p q :=
  ⟨ne_of_rungs hR hac hde (sne (Or.inl h1) (Or.inl h2)) hp hq,
    nadj_disj hR hac hde h1 h2 h3 h4 hp hq⟩
theorem hh_star (hR : IsAppearance J G R) {u x y : W} (hux : J.Adj u x) (huy : J.Adj u y)
    (hxy : x ≠ y) : ∀ p q, (R u x).head? = some p → (R u y).head? = some q → G.Adj p q := by
  intro p q hp hq
  exact (hR.2.2.2.1 u x y hux huy hxy p (mem_of_head hp) q (mem_of_head hq)).2 ⟨hp, hq⟩
end T
section H2
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} [Inhabited V]
theorem nmeet' (hR : IsAppearance J G R) {u x w y : W} (hux : J.Adj u x) (hwy : J.Adj w y)
    (h1 : u ≠ w) (h2 : u ≠ y) (h3 : x ≠ w) (h4 : x ≠ y) : ¬ G.Adj (hd R u x) (hd R w y) := by
  intro h
  rcases meet hR hux hwy h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h2 e
theorem take1 (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    (R u v).take 1 = [hd R u v] := by
  have := hd_head hR h
  rcases hl : R u v with _ | ⟨z, t⟩
  · exact absurd hl (rung_ne hR h)
  · rw [hl] at this; simp at this; simp [this]
theorem atN (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) (hs : (R u v).length ≠ 1)
    {f : V} (hf : f ∈ appVerts J R) (hfn : f ∉ R u v) (ha : G.Adj f (hd R u v)) :
    f ∈ appN J R u := by
  obtain ⟨a, c, hac, hfm⟩ := hf
  by_cases he : s(a, c) = s(u, v)
  · exfalso; apply hfn
    rcases sym2_cases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hfm; exact hfm
    · rw [e1, e2] at hfm; exact (mem_rev hR huv).1 hfm
  · obtain ⟨t, ht1, ht2, hfN, hhN⟩ := adj_cross hR hac huv he hfm (hd_mem hR huv) ha
    rcases hd_N' hR huv hhN with e | ⟨e, h1⟩
    · rw [← e]; exact hfN
    · exact absurd h1 hs
theorem penext {Ws : Set V} (h9 : SPGT.S61f.PenultProp G (appVerts J R) Ws)
    (hR : IsAppearance J G R) {u v x y : W} (huv : J.Adj u v) (hux : J.Adj u x)
    (hvy : J.Adj v y) (hxv : x ≠ v) (hyu : y ≠ u) (hxy : x ≠ y) (hev : Even (R u v).length)
    (hx : hd R u x ∈ Ws) (hy : hd R v y ∈ Ws) (hint : ∀ p ∈ R u v, p ∉ Ws) {f : V}
    (hf : f ∈ appVerts J R) (hfW : f ∈ Ws) :
    (EA G f (hd R u x) ∧ EA G f (hd R u v)) ∨ (EA G f (hd R v y) ∧ EA G f (hd R v u)) := by
  have hne := rung_ne hR huv
  have hpos := List.length_pos_iff.mpr hne
  have h2 : 2 ≤ (R u v).length := by obtain ⟨k, hk⟩ := hev; omega
  have hip : IsInducedPath G (hd R u x :: (R u v ++ [hd R v y])) :=
    ext_path' hR huv hux hvy hxv hyu hxy
  have hTA : ∀ z ∈ hd R u x :: (R u v ++ [hd R v y]), z ∈ appVerts J R := by
    intro z hz
    rcases List.mem_cons.1 hz with hz | hz
    · rw [hz]; exact hd_app hR hux
    rcases List.mem_append.1 hz with hz | hz
    · exact appVerts_of hR huv hz
    · simp at hz; rw [hz]; exact hd_app hR hvy
  have hlen : (hd R u x :: (R u v ++ [hd R v y])).length = (R u v).length + 2 := by simp
  have hL : (hd R u x :: (R u v ++ [hd R v y])).getLast? = some (hd R v y) := by
    rw [← List.cons_append, List.getLast?_append]; simp
  have := h9 _ hip hTA (by omega) (by rw [hlen]; exact hev.add (by decide))
    (by simpa using hx) (by rw [hL]; simpa using hy) (by rw [ext_interior]; exact hint) f hf hfW
  have hg := pen_get this (by omega)
  obtain ⟨g0, g1, gL, gL2⟩ := ext_get (a := hd R u x) (z := hd R v y) hne
  rw [g0, g1, gL, gL2, get0 hR huv, getL hR huv] at hg
  exact hg
theorem penrung {Ws : Set V} (h9 : SPGT.S61f.PenultProp G (appVerts J R) Ws)
    (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) (hev : Even (R u v).length)
    (h4 : 4 ≤ (R u v).length) (hx : hd R u v ∈ Ws) (hy : hd R v u ∈ Ws)
    (hint : ∀ p ∈ (R u v).tail.dropLast, p ∉ Ws) {f : V} (hf : f ∈ appVerts J R)
    (hfW : f ∈ Ws) : ∃ q ∈ R u v, q ∉ appN J R u ∧ q ∉ appN J R v ∧ EA G f q := by
  have hnd := (rung_ip hR huv).2.1
  have := h9 (R u v) (rung_ip hR huv) (fun z hz => appVerts_of hR huv hz) h4 hev
    (by rw [hd_head hR huv]; simpa using hx) (by rw [hd_last hR huv]; simpa using hy) hint f hf hfW
  have hg := pen_get this (by omega)
  have notN : ∀ i (hi : i < (R u v).length), i ≠ 0 → i + 1 ≠ (R u v).length →
      (R u v)[i] ∉ appN J R u ∧ (R u v)[i] ∉ appN J R v := by
    intro i hi h0 hl
    constructor
    · intro hN
      have := (memN hR huv (List.getElem_mem hi)).1 hN
      exact h0 ((head_iff hnd hi).1 this)
    · intro hN
      have := (memN' hR huv (List.getElem_mem hi)).1 hN
      exact hl ((last_iff hnd hi).1 this)
  rcases hg with ⟨-, h⟩ | ⟨-, h⟩
  · have hn := notN 1 (by omega) (by omega) (by omega)
    exact ⟨_, List.getElem_mem _, hn.1, hn.2, h⟩
  · have hn := notN ((R u v).length - 2) (by omega) (by omega) (by omega)
    exact ⟨_, List.getElem_mem _, hn.1, hn.2, h⟩
end H2
structure Cfg {W V : Type*} [Inhabited V] (J : SimpleGraph W) (R : W → W → List V)
    (X A B : Set V) (b v1 v2 : W) : Prop where
  h1 : J.Adj b v1
  h2 : J.Adj b v2
  h12 : J.Adj v1 v2
  e1A : hd R b v1 ∈ A
  e2B : hd R b v2 ∈ B
  gs : (R v1 v2).length = 1
  gX : hd R v1 v2 ∈ X
  hev : Even (R b v1).length
section M
variable {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] {J : SimpleGraph W}
  {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V} {b v1 v2 : W}
theorem Cfg.odd2 (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) : Odd (R b v2).length := by
  have := par3 S.app K.h1 K.h12 K.h2
  rw [K.gs] at this
  obtain ⟨k, hk⟩ := K.hev
  rcases Nat.even_or_odd (R b v2).length with h | h
  · exfalso; obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := this; omega
  · exact h
theorem Cfg.len1 (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) : 2 ≤ (R b v1).length := by
  have := List.length_pos_iff.mpr (rung_ne S.app K.h1)
  obtain ⟨k, hk⟩ := K.hev; omega
theorem Cfg.gsym (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) :
    hd R v2 v1 = hd R v1 v2 := (single_eq S.app K.h12 K.gs).symm
theorem Cfg.e3X (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) {y : W} (hy : J.Adj b y)
    (y1 : y ≠ v1) (y2 : y ≠ v2) : hd R b y ∈ X :=
  S.third K.h1 K.h2 hy y1 y2 K.e1A K.e2B
theorem Ctx.nbrs3 (S : Ctx G J R X A B) (u : W) :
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
theorem Ctx.two_X (S : Ctx G J R X A B) {u : W} (hB : ∀ y, J.Adj u y → hd R u y ∉ B) :
    ∃ x1 x2, x1 ≠ x2 ∧ J.Adj u x1 ∧ J.Adj u x2 ∧ hd R u x1 ∈ X ∧ hd R u x2 ∈ X := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := S.nbrs3 u
  have p1 := S.noB_X ha hb hab hB
  have p2 := S.noB_X ha hc hac hB
  have p3 := S.noB_X hb hc hbc hB
  by_cases xa : hd R u a ∈ X
  · by_cases xb : hd R u b ∈ X
    · exact ⟨a, b, hab, ha, hb, xa, xb⟩
    · rcases p3 with h | h
      · exact absurd h xb
      · exact ⟨a, c, hac, ha, hc, xa, h⟩
  · rcases p1 with h | h
    · exact absurd h xa
    rcases p2 with h' | h'
    · exact absurd h' xa
    exact ⟨b, c, hbc, hb, hc, h, h'⟩
theorem step1 (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) {x : W} (hx : J.Adj v2 x)
    (hX : hd R v2 x ∈ X) : x = v1 := by
  have hR := S.app
  by_contra hxv
  obtain ⟨v3, h3, d31, d32⟩ := three_nbrs S.conn b v1 v2 K.h1.ne.symm K.h2.ne.symm
  have e3X := K.e3X S h3 d31 d32
  have e1X : hd R b v1 ∉ X := fun h => S.XA _ h K.e1A
  have e2X : hd R b v2 ∉ X := fun h => S.XB _ h K.e2B
  have d02 : b ≠ v2 := K.h2.ne
  have d01 : b ≠ v1 := K.h1.ne
  have d12 : v1 ≠ v2 := K.h12.ne
  have hxv2 : x ≠ v2 := hx.ne.symm
  have noX : ∀ p ∈ R b v1, p ∉ X := by
    intro p hp hpX
    have hL3h : ((R b v3).take 1).head? = some (hd R b v3) := by rw [take1 hR h3]; rfl
    have ip3 := ip_take (rung_ip hR h3) (t := 1) one_pos
    have hA3 : ∀ z ∈ (R b v3).take 1, z ∈ appVerts J R :=
      fun z hz => appVerts_of hR h3 (List.mem_of_mem_take hz)
    have hX3 : ∃ z ∈ (R b v3).take 1, z ∈ X := ⟨hd R b v3, by rw [take1 hR h3]; simp, e3X⟩
    have t13 : SPGT.S61f.TrackPair G (R b v1) ((R b v3).take 1) :=
      tp_star hR K.h1 h3 d31.symm (fun p hp => hp) (fun q hq => List.mem_of_mem_take hq) rfl
        (take_head one_pos)
    by_cases hxb : x = b
    · rw [hxb] at hX
      have hX2 : ∃ z ∈ R b v2, z ∈ X := ⟨hd R v2 b, (mem_rev hR K.h2).1 (hd_mem hR K.h2.symm), hX⟩
      rcases c10w S.p9X (hd_head hR K.h1) (hd_head hR K.h2) hL3h (rung_ip hR K.h1)
        (rung_ip hR K.h2) ip3 (fun z hz => appVerts_of hR K.h1 hz)
        (fun z hz => appVerts_of hR K.h2 hz) hA3 ⟨p, hp, hpX⟩ hX2 hX3
        (tp_star hR K.h1 K.h2 d12 (fun p hp => hp) (fun q hq => hq) rfl rfl) t13
        (tp_star hR K.h2 h3 d32.symm (fun p hp => hp) (fun q hq => List.mem_of_mem_take hq) rfl
          (take_head one_pos))
        with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact e1X h
      · exact e1X h
      · exact e2X h
    · have hL2h : (R b v2 ++ (R v2 x).take 1).head? = some (hd R b v2) := by
        rw [head_app (rung_ne hR K.h2)]; exact hd_head hR K.h2
      have ip2 : IsInducedPath G (R b v2 ++ (R v2 x).take 1) := ip_K2 hR K.h2 hx hxb one_pos
      have hA2 : ∀ z ∈ R b v2 ++ (R v2 x).take 1, z ∈ appVerts J R := by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact appVerts_of hR K.h2 hz
        · exact appVerts_of hR hx (List.mem_of_mem_take hz)
      have hX2 : ∃ z ∈ R b v2 ++ (R v2 x).take 1, z ∈ X :=
        ⟨hd R v2 x, List.mem_append_right _ (by rw [take1 hR hx]; simp), hX⟩
      have t12 : SPGT.S61f.TrackPair G (R b v1) (R b v2 ++ (R v2 x).take 1) := by
        apply tp_symm
        refine tp_app (rung_ne hR K.h2)
          (tp_star hR K.h2 K.h1 d12.symm (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
          (hh_star hR K.h2 K.h1 d12.symm)
        intro p hp q hq
        exact dis hR hx K.h1 d02.symm d12.symm hxb hxv (List.mem_of_mem_take hp) hq
      have t23 : SPGT.S61f.TrackPair G (R b v2 ++ (R v2 x).take 1) ((R b v3).take 1) := by
        refine tp_app (rung_ne hR K.h2)
          (tp_star hR K.h2 h3 d32.symm (fun p hp => hp) (fun q hq => List.mem_of_mem_take hq) rfl
            (take_head one_pos)) ?_ ?_
        · intro p hp q hq
          rw [take1 hR hx, List.mem_singleton] at hp
          rw [take1 hR h3, List.mem_singleton] at hq
          rw [hp, hq]
          constructor
          · intro e
            rcases hd_eq hR hx h3 e with ⟨e1, -⟩ | ⟨e1, -⟩
            · exact d02 e1.symm
            · exact d32 e1.symm
          · intro ha
            rcases meet hR hx h3 ha with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, s1, s2⟩ | ⟨e, -⟩
            · exact d02 e.symm
            · exact d32 e.symm
            · exact hxb e
            · have hp3 := par3 hR K.h2 hx (e ▸ h3)
              rw [s1, e, s2] at hp3
              obtain ⟨m, hm⟩ := hp3
              obtain ⟨n, hn⟩ := K.odd2 S
              omega
            · exact d32 e.symm
        · intro p q hp hq
          rw [take_head one_pos] at hq
          exact hh_star hR K.h2 h3 d32.symm p q hp hq
      rcases c10w S.p9X (hd_head hR K.h1) hL2h hL3h (rung_ip hR K.h1) ip2 ip3
        (fun z hz => appVerts_of hR K.h1 hz) hA2 hA3 ⟨p, hp, hpX⟩ hX2 hX3 t12 t13 t23
        with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact e1X h
      · exact e1X h
      · exact e2X h
  rcases penext S.p9X hR K.h1 h3 K.h12 d31 d02.symm d32 K.hev e3X K.gX noX (hd_app hR hx) hX with
    ⟨-, h | h⟩ | ⟨-, h | h⟩
  · exact S.XA _ (h ▸ hX) K.e1A
  · rcases meet hR hx K.h1 h with e | ⟨e, -⟩ | ⟨e, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact d02 e.symm
    · exact d12 e.symm
    · rw [e] at s hX
      rw [single_eq hR K.h2.symm s] at hX
      exact S.XB _ hX K.e2B
    · exact hxv e
    · exact d12 e.symm
  · rcases hd_eq hR hx K.h1.symm h with ⟨e, -⟩ | ⟨e, -⟩
    · exact d12 e.symm
    · exact d02 e.symm
  · rcases meet hR hx K.h1.symm h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, s1, s2⟩ | ⟨e, -⟩
    · exact d12 e.symm
    · exact d02 e.symm
    · exact hxv e
    · have := K.hev
      rw [← len_symm hR K.h1, s2] at this
      exact absurd this (by decide)
    · exact d02 e.symm
theorem step2 (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) :
    ∃ w4, J.Adj v2 w4 ∧ w4 ≠ b ∧ w4 ≠ v1 ∧ hd R v2 w4 ∈ A ∧ hd R v2 b ∈ B ∧
      (R b v2).length = 1 ∧ ∀ y, J.Adj v2 y → y = b ∨ y = v1 ∨ y = w4 := by
  have hR := S.app
  have d02 : b ≠ v2 := K.h2.ne
  have d01 : b ≠ v1 := K.h1.ne
  have d12 : v1 ≠ v2 := K.h12.ne
  obtain ⟨w4, hw4, w4b, w4v1⟩ := three_nbrs S.conn v2 b v1 d02 d12
  have n4 : hd R v2 w4 ∉ X := fun h => w4v1 (step1 S K hw4 h)
  have nb : hd R v2 b ∉ X := fun h => d01 (step1 S K K.h2.symm h)
  have nB4 : hd R v2 w4 ∉ B := by
    intro h
    have := S.c8 _ _ (hd_app hR K.h1) (hd_app hR hw4) K.e1A h
    exact nmeet' hR K.h1 hw4 d02 w4b.symm d12 w4v1.symm this
  have sA := S.satA v2 b w4 K.h2.symm hw4 w4b.symm
  have sB := S.satB v2 b w4 K.h2.symm hw4 w4b.symm
  have hbB : hd R v2 b ∈ B := by
    rcases sB with (h | h) | (h | h)
    · exact absurd h nb
    · exact h
    · exact absurd h n4
    · exact absurd h nB4
  have h4A : hd R v2 w4 ∈ A := by
    rcases sA with (h | h) | (h | h)
    · exact absurd h nb
    · exact absurd hbB (S.AB _ h)
    · exact absurd h n4
    · exact h
  have hs : (R b v2).length = 1 := by
    have := S.c8 _ _ (hd_app hR hw4) (hd_app hR K.h2) h4A K.e2B
    rcases meet hR hw4 K.h2 this with e | ⟨e, s⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
    · exact absurd e.symm d02
    · exact s
    · exact absurd e w4b
    · exact absurd e.symm hw4.ne
    · exact absurd e w4b
  refine ⟨w4, hw4, w4b, w4v1, h4A, hbB, hs, ?_⟩
  intro y hy
  by_contra hno
  push Not at hno
  obtain ⟨yb, yv1, yw4⟩ := hno
  have ny : hd R v2 y ∉ X := fun h => yv1 (step1 S K hy h)
  have a1 := S.satA v2 b y K.h2.symm hy (Ne.symm yb)
  have b1 := S.satB v2 w4 y hw4 hy (Ne.symm yw4)
  have yA : hd R v2 y ∈ A := by
    rcases a1 with (h | h) | (h | h)
    · exact absurd h nb
    · exact absurd hbB (S.AB _ h)
    · exact absurd h ny
    · exact h
  have yB : hd R v2 y ∈ B := by
    rcases b1 with (h | h) | (h | h)
    · exact absurd h n4
    · exact absurd h nB4
    · exact absurd h ny
    · exact h
  exact S.AB _ yA yB
theorem step3a (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) {w4 : W} (w4b : w4 ≠ b)
    (w4v1 : w4 ≠ v1) (w4v2 : w4 ≠ v2) {x : W} (hx : J.Adj w4 x) : hd R w4 x ∉ B := by
  have hR := S.app
  intro h
  have := S.c8 _ _ (hd_app hR K.h1) (hd_app hR hx) K.e1A h
  rcases meet hR K.h1 hx this with e | ⟨e, s⟩ | ⟨e, -⟩ | ⟨e, s, -⟩ | ⟨-, e, -⟩
  · exact w4b e.symm
  · rw [← e] at s hx h
    rw [single_eq hR hx s] at h
    exact S.XB _ (K.e3X S hx.symm w4v1 w4v2) h
  · exact w4v1 e.symm
  · have := K.hev
    rw [s] at this
    exact absurd this (by decide)
  · exact w4v1 e.symm
end M
end SPGT.S61J
open StrongPerfectGraph.Main SPGT SPGT.S61 SPGT.S61L
namespace SPGT.S61J
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
section P
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
theorem par4 (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hbc : J.Adj b c)
    (hcd : J.Adj c d) (hda : J.Adj d a) :
    Even ((R a b).length + (R b c).length + (R c d).length + (R d a).length) := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  apply ZMod.natCast_eq_zero_iff_even.mp
  push_cast
  rw [← hcol _ _ hab, ← hcol _ _ hbc, ← hcol _ _ hcd, ← hcol _ _ hda]
  generalize col a = x; generalize col b = y; generalize col c = z; generalize col d = w
  revert x y z w; decide
end P
section M
variable {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] {J : SimpleGraph W}
  {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V} {b v1 v2 : W}
theorem step3K (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) {w4 : W} (hw4 : J.Adj v2 w4)
    (w4b : w4 ≠ b) (w4v1 : w4 ≠ v1) (e4A : hd R v2 w4 ∈ A) (e2'B : hd R v2 b ∈ B)
    (s2 : (R b v2).length = 1) {v3 : W} (h3 : J.Adj b v3) (d31 : v3 ≠ v1) (d32 : v3 ≠ v2)
    (H : ¬ (w4 = v3 ∧ (R b v3).length = 1)) {x : W} (hx : J.Adj w4 x) (hX : hd R w4 x ∈ X) :
    EA G (hd R w4 x) (hd R v1 v2) ∨ EA G (hd R w4 x) (hd R b v3) := by
  have hR := S.app
  have d02 : b ≠ v2 := K.h2.ne
  have d01 : b ≠ v1 := K.h1.ne
  have d12 : v1 ≠ v2 := K.h12.ne
  have w4v2 : w4 ≠ v2 := hw4.ne.symm
  have e3X := K.e3X S h3 d31 d32
  by_contra hno
  simp only [EA, not_or] at hno
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hno
  have gs' : (R v2 v1).length = 1 := by rw [len_symm hR K.h12]; exact K.gs
  have R21 : R v2 v1 = [hd R v1 v2] := by rw [single_R hR K.h12.symm gs', K.gsym S]
  have s2' : (R v2 b).length = 1 := by rw [len_symm hR K.h2]; exact s2
  have R2b : R v2 b = [hd R v2 b] := single_R hR K.h2.symm s2'
  have hL3h : (R v2 b ++ (R b v3).take 1).head? = some (hd R v2 b) := by
    rw [head_app (rung_ne hR K.h2.symm)]; exact hd_head hR K.h2.symm
  have ip3 : IsInducedPath G (R v2 b ++ (R b v3).take 1) := ip_K2 hR K.h2.symm h3 d32 one_pos
  have hA3 : ∀ z ∈ R v2 b ++ (R b v3).take 1, z ∈ appVerts J R := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact appVerts_of hR K.h2.symm hz
    · exact appVerts_of hR h3 (List.mem_of_mem_take hz)
  have hX3 : ∃ z ∈ R v2 b ++ (R b v3).take 1, z ∈ X :=
    ⟨hd R b v3, List.mem_append_right _ (by rw [take1 hR h3]; simp), e3X⟩
  have hX2 : ∃ z ∈ R v2 v1, z ∈ X := ⟨hd R v1 v2, by rw [R21]; simp, K.gX⟩
  have tA : SPGT.S61f.TrackPair G (R v2 w4) (R v2 b ++ (R b v3).take 1) := by
    apply tp_symm
    refine tp_app (rung_ne hR K.h2.symm)
      (tp_star hR K.h2.symm hw4 w4b.symm (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
      (hh_star hR K.h2.symm hw4 w4b.symm)
    intro p hp q hq
    rw [take1 hR h3, List.mem_singleton] at hp
    have pm : p ∈ R b v3 := hp ▸ hd_mem hR h3
    have hne : s(b, v3) ≠ s(v2, w4) := sne (Or.inl d02) (Or.inl w4b.symm)
    refine ⟨ne_of_rungs hR h3 hw4 hne pm hq, ?_⟩
    intro ha
    obtain ⟨t, ht1, ht2, hpN, hqN⟩ := adj_cross hR h3 hw4 hne pm hq ha
    rw [hp] at hpN
    rcases hd_N' hR h3 hpN with e | ⟨e, s⟩
    · rw [e] at ht2
      rcases ht2 with e' | e'
      · exact d02 e'
      · exact w4b e'.symm
    · rw [e] at ht2
      rcases ht2 with e' | e'
      · exact d32 e'
      · exact H ⟨e'.symm, s⟩
  have tB : SPGT.S61f.TrackPair G (R v2 v1) (R v2 b ++ (R b v3).take 1) := by
    apply tp_symm
    refine tp_app (rung_ne hR K.h2.symm)
      (tp_star hR K.h2.symm K.h12.symm d01 (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
      (hh_star hR K.h2.symm K.h12.symm d01)
    intro p hp q hq
    exact dis hR h3 K.h12.symm d02 d01 d32 d31 (List.mem_of_mem_take hp) hq
  have fin : ∀ {L1 : List V}, L1.head? = some (hd R v2 w4) → IsInducedPath G L1 →
      (∀ z ∈ L1, z ∈ appVerts J R) → (∃ z ∈ L1, z ∈ X) →
      SPGT.S61f.TrackPair G L1 (R v2 v1) →
      SPGT.S61f.TrackPair G L1 (R v2 b ++ (R b v3).take 1) → False := by
    intro L1 h1 ip1 hA1 hX1 t12 t13
    rcases c10w S.p9X h1 (hd_head hR K.h12.symm) hL3h ip1 (rung_ip hR K.h12.symm) ip3 hA1
      (fun z hz => appVerts_of hR K.h12.symm hz) hA3 hX1 hX2 hX3 t12 t13 tB
      with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact S.XA _ h e4A
    · exact S.XA _ h e4A
    · exact S.XB _ h e2'B
  by_cases hxv2 : x = v2
  · rw [hxv2] at hX
    exact fin (hd_head hR hw4) (rung_ip hR hw4) (fun z hz => appVerts_of hR hw4 hz)
      ⟨hd R w4 v2, (mem_rev hR hw4).1 (hd_mem hR hw4.symm), hX⟩
      (tp_star hR hw4 K.h12.symm w4v1 (fun p hp => hp) (fun q hq => hq) rfl rfl) tA
  · have hM : ∀ p ∈ (R w4 x).take 1, p = hd R w4 x := by
      intro p hp; rw [take1 hR hx, List.mem_singleton] at hp; exact hp
    refine fin (by rw [head_app (rung_ne hR hw4)]; exact hd_head hR hw4)
      (ip_K2 hR hw4 hx hxv2 one_pos) ?_ ⟨hd R w4 x, List.mem_append_right _
        (by rw [take1 hR hx]; simp), hX⟩ ?_ ?_
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact appVerts_of hR hw4 hz
      · exact appVerts_of hR hx (List.mem_of_mem_take hz)
    · refine tp_app (rung_ne hR hw4)
        (tp_star hR hw4 K.h12.symm w4v1 (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
        (hh_star hR hw4 K.h12.symm w4v1)
      intro p hp q hq
      rw [hM p hp]
      rw [R21, List.mem_singleton] at hq
      rw [hq]
      exact ⟨n1, n2⟩
    · refine tp_app (rung_ne hR hw4) tA ?_ ?_
      · intro p hp q hq
        rw [hM p hp]
        rcases List.mem_append.1 hq with hq | hq
        · rw [R2b, List.mem_singleton] at hq
          rw [hq]
          constructor
          · intro e
            rcases hd_eq hR hx K.h2.symm e with ⟨e1, -⟩ | ⟨e1, -⟩
            · exact w4v2 e1
            · exact w4b e1
          · intro ha
            rcases meet hR hx K.h2.symm ha with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, s1, s2⟩ | ⟨e, -⟩
            · exact w4v2 e
            · exact w4b e
            · exact hxv2 e
            · have hN1 : hd R w4 x ∈ appN J R b := by
                have := single_N hR hx s1
                rw [← e]; exact this
              exact n4 (adjN hR hN1 (hd_N hR h3) n3)
            · exact w4b e
        · rw [take1 hR h3, List.mem_singleton] at hq
          rw [hq]
          exact ⟨n3, n4⟩
      · intro p q hp hq
        rw [hL3h] at hq
        rw [hd_head hR hw4] at hp
        rw [← Option.some_inj.1 hp, ← Option.some_inj.1 hq]
        exact hd_adj hR hw4 K.h2.symm w4b
theorem step3b (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) {w4 : W} (hw4 : J.Adj v2 w4)
    (w4b : w4 ≠ b) (w4v1 : w4 ≠ v1) (e4A : hd R v2 w4 ∈ A) (e2'B : hd R v2 b ∈ B)
    (s2 : (R b v2).length = 1) (N2 : ∀ y, J.Adj v2 y → y = b ∨ y = v1 ∨ y = w4) {v3 : W}
    (h3 : J.Adj b v3) (d31 : v3 ≠ v1) (d32 : v3 ≠ v2) : w4 = v3 ∧ (R b v3).length = 1 := by
  have hR := S.app
  have d02 : b ≠ v2 := K.h2.ne
  have d01 : b ≠ v1 := K.h1.ne
  have d12 : v1 ≠ v2 := K.h12.ne
  have w4v2 : w4 ≠ v2 := hw4.ne.symm
  have d3b : v3 ≠ b := h3.ne.symm
  by_contra H
  have noB := fun x (hx : J.Adj w4 x) => step3a S K w4b w4v1 w4v2 hx
  have T : ∀ x, J.Adj w4 x → hd R w4 x ∈ X →
      (x = v1 ∧ J.Adj w4 v1 ∧ (R w4 v1).length = 1) ∨ (x = b ∧ J.Adj w4 b ∧ (R w4 b).length = 1) ∨
      (x = v3 ∧ J.Adj w4 v3 ∧ (R w4 v3).length = 1 ∧ (R b v3).length = 1) ∨
      (x = b ∧ w4 = v3 ∧ J.Adj w4 b ∧ (R w4 b).length = 2) := by
    intro x hx hX
    rcases step3K S K hw4 w4b w4v1 e4A e2'B s2 h3 d31 d32 H hx hX with (e | e) | (e | e)
    · exfalso
      rcases hd_eq hR hx K.h12 e with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact w4v1 e1
      · exact w4v2 e1
    · rcases meet hR hx K.h12 e with e' | ⟨e', -⟩ | ⟨e', s⟩ | ⟨e', s, -⟩ | ⟨e', -⟩
      · exact absurd e' w4v1
      · exact absurd e' w4v2
      · subst e'; exact Or.inl ⟨rfl, hx, s⟩
      · exfalso
        rw [e'] at s hX hx
        rw [single_eq hR hx s] at hX
        exact S.XA _ hX e4A
      · exact absurd e' w4v2
    · exfalso
      rcases hd_eq hR hx h3 e with ⟨e1, -⟩ | ⟨e1, e2, s⟩
      · exact w4b e1
      · apply H
        refine ⟨e1, ?_⟩
        rw [← len_symm hR h3, ← e1, ← e2]; exact s
    · rcases meet hR hx h3 e with e' | ⟨e', s⟩ | ⟨e', s⟩ | ⟨e', s, s'⟩ | ⟨e', e'', s⟩
      · exact absurd e' w4b
      · exact absurd ⟨e', s⟩ H
      · subst e'; exact Or.inr (Or.inl ⟨rfl, hx, s⟩)
      · subst e'; exact Or.inr (Or.inr (Or.inl ⟨rfl, hx, s, s'⟩))
      · subst e''; exact Or.inr (Or.inr (Or.inr ⟨rfl, e', hx, s⟩))
  have hAC : J.Adj w4 v1 → (R w4 v1).length = 1 → J.Adj w4 v3 → (R w4 v3).length = 1 →
      (R b v3).length = 1 → False := by
    intro a1 s1 a3 s3 s3'
    have := par4 hR K.h1 a1.symm a3 h3.symm
    rw [len_symm hR a1, s1, s3, len_symm hR h3, s3'] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨n, hn⟩ := K.hev
    omega
  have hAD : J.Adj w4 v1 → (R w4 v1).length = 1 → J.Adj w4 b → (R w4 b).length = 2 → False := by
    intro a1 s1 ab s2'
    have := par3 hR K.h1 a1.symm ab.symm
    rw [len_symm hR a1, s1, len_symm hR ab, s2'] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨n, hn⟩ := K.hev
    omega
  obtain ⟨x1, x2, d, hx1, hx2, hX1, hX2⟩ := S.two_X noB
  have tB : J.Adj w4 b ∧ (R w4 b).length = 1 := by
    rcases T x1 hx1 hX1 with ⟨r1, a1, s1⟩ | ⟨r1, a1, s1⟩ | ⟨r1, a1, s1, t1⟩ | ⟨r1, q1, a1, s1⟩ <;>
    rcases T x2 hx2 hX2 with ⟨r2, a2, s2⟩ | ⟨r2, a2, s2⟩ | ⟨r2, a2, s2, t2⟩ | ⟨r2, q2, a2, s2⟩
    all_goals first
      | exact ⟨a1, s1⟩
      | exact ⟨a2, s2⟩
      | exact absurd (r1.trans r2.symm) d
      | exact (hAC a1 s1 a2 s2 t2).elim
      | exact (hAC a2 s2 a1 s1 t1).elim
      | exact (hAD a1 s1 a2 s2).elim
      | exact (hAD a2 s2 a1 s1).elim
      | skip
    · rw [q2] at a1; exact (J.irrefl a1).elim
    · rw [q1] at a2; exact (J.irrefl a2).elim
  have Nw4 : ∀ y, J.Adj w4 y → y = v1 ∨ y = b ∨ y = v2 := by
    intro y hy
    by_contra hno
    push Not at hno
    obtain ⟨y1, yb, y2⟩ := hno
    have ny : hd R w4 y ∉ X := by
      intro hX
      rcases T y hy hX with ⟨r, -⟩ | ⟨r, -⟩ | ⟨r, a, s, s'⟩ | ⟨r, -⟩
      · exact y1 r
      · exact yb r
      · rw [r] at y1
        exact tri_single hR tB.1.symm a h3 (by rw [len_symm hR tB.1]; exact tB.2) s s'
      · exact yb r
    have n2 : hd R w4 v2 ∉ X := by
      intro hX
      rcases T v2 hw4.symm hX with ⟨r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩
      · exact d12 r.symm
      · exact d02 r.symm
      · exact d32 r.symm
      · exact d02 r.symm
    rcases S.noB_X hy hw4.symm y2 noB with h | h
    · exact ny h
    · exact n2 h
  have w4v3 : w4 ≠ v3 := by
    intro e
    apply H
    refine ⟨e, ?_⟩
    rw [← e, len_symm hR tB.1]; exact tB.2
  have key := all_in_closed S.conn (S := ({b, v1} : Finset W)) Finset.card_le_two
    (C := {z | z = v2 ∨ z = w4}) (b := v2) (Or.inl rfl) (by simp [d02.symm, d12.symm]) (by
      intro z hz hzS y hy hyS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
      rcases hz with hz | hz
      · rw [hz] at hy
        rcases N2 y hy with e | e | e
        · exact absurd e hyS.1
        · exact absurd e hyS.2
        · exact Or.inr e
      · rw [hz] at hy
        rcases Nw4 y hy with e | e | e
        · exact absurd e hyS.2
        · exact absurd e hyS.1
        · exact Or.inl e) v3 (by simp [d3b, d31])
  rcases key with e | e
  · exact d32 e
  · exact w4v3 e.symm
end M
end SPGT.S61J
open StrongPerfectGraph.Main SPGT SPGT.S61 SPGT.S61L
namespace SPGT.S61J
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
def Out3 {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V) (X : Set V) : Prop :=
  (IsK4Graph J ∧ ∃ c₁ c₂, J.Adj c₁ c₂ ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length) ∨
  (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
  (IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed : V, R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (∀ x ∈ appVerts J R, x ∈ X → x = ea ∨ x = eb ∨ x = ec ∨ x = ed) ∧
        ¬ (ea ∈ X ∧ eb ∈ X ∧ ec ∈ X ∧ ed ∈ X))
section M
variable {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] [Fintype V] [DecidableEq V]
  {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V} {X A B : Set V} {b v1 v2 : W}
theorem fromN (hR : IsAppearance J G R) {u : W} {f : V} (hf : f ∈ appN J R u) :
    ∃ y, J.Adj u y ∧ f = hd R u y := by
  obtain ⟨y, hy, hh⟩ := hf
  exact ⟨y, hy, Option.some_inj.1 (hh.symm.trans (hd_head hR hy))⟩
theorem main (S : Ctx G J R X A B) (K : Cfg J R X A B b v1 v2) : Out3 J R X := by
  have hR := S.app
  have d02 : b ≠ v2 := K.h2.ne
  have d01 : b ≠ v1 := K.h1.ne
  have d12 : v1 ≠ v2 := K.h12.ne
  have e1X : hd R b v1 ∉ X := fun h => S.XA _ h K.e1A
  have e2X : hd R b v2 ∉ X := fun h => S.XB _ h K.e2B
  have n1 : (R b v1).length ≠ 1 := by intro h; have := K.hev; rw [h] at this; exact absurd this (by decide)
  have l1 := K.len1 S
  obtain ⟨w4, hw4, w4b, w4v1, e4A, e2'B, s2, N2⟩ := step2 S K
  have w4v2 : w4 ≠ v2 := hw4.ne.symm
  have noB : ∀ x, J.Adj w4 x → hd R w4 x ∉ B := fun x hx => step3a S K w4b w4v1 w4v2 hx
  obtain ⟨v3, h3, d31, d32⟩ := three_nbrs S.conn b v1 v2 K.h1.ne.symm K.h2.ne.symm
  obtain ⟨e43, s3⟩ := step3b S K hw4 w4b w4v1 e4A e2'B s2 N2 h3 d31 d32
  rw [← e43] at h3 s3
  have Nb : ∀ y, J.Adj b y → y = v1 ∨ y = v2 ∨ y = w4 := by
    intro y hy
    by_cases y1 : y = v1
    · exact Or.inl y1
    by_cases y2 : y = v2
    · exact Or.inr (Or.inl y2)
    exact Or.inr (Or.inr (step3b S K hw4 w4b w4v1 e4A e2'B s2 N2 hy y1 y2).1.symm)
  have hall : ∀ z, z = b ∨ z = v1 ∨ z = v2 ∨ z = w4 := by
    intro z
    by_cases hz : z ∈ ({v1, w4} : Finset W)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    have key := all_in_closed S.conn (S := ({v1, w4} : Finset W)) Finset.card_le_two
      (C := {z | z = b ∨ z = v2}) (b := b) (Or.inl rfl) (by simp [d01, w4b.symm]) (by
        intro x hx hxS y hy hyS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
        rcases hx with hx | hx
        · rw [hx] at hy
          rcases Nb y hy with e | e | e
          · exact absurd e hyS.1
          · exact Or.inr e
          · exact absurd e hyS.2
        · rw [hx] at hy
          rcases N2 y hy with e | e | e
          · exact Or.inl e
          · exact absurd e hyS.1
          · exact absurd e hyS.2) z hz
    rcases key with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have h14 : J.Adj v1 w4 := by
    obtain ⟨y, hy, yb, y2⟩ := three_nbrs S.conn v1 b v2 d01 d12.symm
    rcases hall y with e | e | e | e
    · exact absurd e yb
    · rw [e] at hy; exact absurd hy (J.irrefl)
    · exact absurd e y2
    · rw [e] at hy; exact hy
  have a01 := K.h1
  have a02 := K.h2
  have a12 := K.h12
  have hadj : ∀ a c, J.Adj a c ↔ a ≠ c := by
    intro a c
    constructor
    · exact fun h => h.ne
    · intro hac
      rcases hall a with ha | ha | ha | ha <;> rcases hall c with hc | hc | hc | hc <;>
        rw [ha, hc] at hac ⊢ <;>
        first
        | exact absurd rfl hac
        | assumption
        | exact SimpleGraph.Adj.symm (by assumption)
  have hK : IsK4Graph J :=
    k4_of hadj (card4 d01 d02 w4b.symm d12 w4v1.symm w4v2.symm hall)
  have N1 : ∀ y, J.Adj v1 y → y = b ∨ y = v2 ∨ y = w4 := by
    intro y hy
    rcases hall y with e | e | e | e
    · exact Or.inl e
    · rw [e] at hy; exact absurd hy (J.irrefl)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have e3X : hd R b w4 ∈ X := K.e3X S h3 w4v1 w4v2
  have e3s : hd R w4 b = hd R b w4 := (single_eq hR h3 s3).symm
  have s3' : (R w4 b).length = 1 := by rw [len_symm hR h3]; exact s3
  have s2' : (R v2 b).length = 1 := by rw [len_symm hR K.h2]; exact s2
  have ev4 : Even (R v2 w4).length := by
    have := par3 hR K.h2 hw4 h3
    rw [s2, s3] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m - 1, by omega⟩
  have l4 : 2 ≤ (R v2 w4).length := by
    have := List.length_pos_iff.mpr (rung_ne hR hw4)
    obtain ⟨k, hk⟩ := ev4; omega
  have hX41 : hd R w4 v1 ∈ X ∨ hd R w4 v2 ∈ X := S.noB_X h14.symm hw4.symm d12 noB
  by_cases hI : ∀ p ∈ R b v1, p ∉ X
  · 
    have pe : ∀ {f : V}, f ∈ appVerts J R → f ∈ X →
        (EA G f (hd R b w4) ∧ EA G f (hd R b v1)) ∨ (EA G f (hd R v1 v2) ∧ EA G f (hd R v1 b)) :=
      fun hf hfX => penext S.p9X hR K.h1 h3 K.h12 w4v1 d02.symm w4v2 K.hev e3X K.gX hI hf hfX
    have n42 : hd R w4 v2 ∉ X := by
      intro hX
      rcases pe (hd_app hR hw4.symm) hX with ⟨-, h | h⟩ | ⟨-, h | h⟩
      · exact S.XA _ (h ▸ hX) K.e1A
      · exact nmeet' hR hw4.symm K.h1 w4b w4v1 d02.symm d12.symm h
      · rcases hd_eq hR hw4.symm K.h1.symm h with ⟨e, -⟩ | ⟨e, -⟩
        · exact w4v1 e
        · exact w4b e
      · exact nmeet' hR hw4.symm K.h1.symm w4v1 w4b d12.symm d02.symm h
    have x41 : hd R w4 v1 ∈ X := hX41.resolve_right n42
    have s41 : (R w4 v1).length = 1 := by
      rcases pe (hd_app hR h14.symm) x41 with ⟨-, h | h⟩ | ⟨-, h | h⟩
      · exact absurd (h ▸ x41) e1X
      · rcases meet hR h14.symm K.h1 h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, s⟩ | ⟨e, -⟩
        · exact absurd e w4b
        · exact absurd e w4v1
        · exact absurd e.symm d01
        · exact absurd s n1
        · exact absurd e w4v1
      · rcases hd_eq hR h14.symm K.h1.symm h with ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd e w4v1
        · exact absurd e w4b
      · rcases meet hR h14.symm K.h1.symm h with e | ⟨e, -⟩ | ⟨-, s⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd e w4v1
        · exact absurd e w4b
        · exact s
        · exact absurd e d01.symm
        · exact absurd e w4b
    have memb : ∀ x ∈ appVerts J R, x ∈ X →
        x = hd R b w4 ∨ x = hd R w4 v1 ∨ x = hd R v1 v2 ∨ x = hd R v2 b := by
      intro f hf hfX
      rcases pe hf hfX with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rcases h1' with h | -
        · exact Or.inl h
        rcases h2' with h' | h'
        · exact absurd (h' ▸ hfX) e1X
        obtain ⟨y, hy, rfl⟩ := fromN hR (atN hR K.h1 n1 hf (fun hm => hI f hm hfX) h')
        rcases Nb y hy with e | e | e
        · rw [e] at hfX; exact absurd hfX e1X
        · rw [e] at hfX; exact absurd hfX e2X
        · rw [e]; exact Or.inl rfl
      · rcases h1' with h | -
        · exact Or.inr (Or.inr (Or.inl h))
        have nf : f ∉ R v1 b := fun hm => hI f ((mem_rev hR K.h1).1 hm) hfX
        rcases h2' with h' | h'
        · exact absurd (h' ▸ hd_mem hR K.h1.symm) nf
        have n1' : (R v1 b).length ≠ 1 := by rw [len_symm hR K.h1]; exact n1
        obtain ⟨y, hy, rfl⟩ := fromN hR (atN hR K.h1.symm n1' hf nf h')
        rcases N1 y hy with e | e | e
        · rw [e] at nf; exact absurd (hd_mem hR K.h1.symm) nf
        · rw [e]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [e, ← single_eq hR h14.symm s41]; exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr ⟨hK, b, w4, v1, v2, w4b.symm, d01, d02, w4v1, w4v2, d12,
      hd R b w4, hd R w4 v1, hd R v1 v2, hd R v2 b, single_R hR h3 s3,
      single_R hR h14.symm s41, single_R hR K.h12 K.gs, single_R hR K.h2.symm s2', memb, ?_⟩)
    rintro ⟨-, -, -, h⟩
    rw [single_eq hR K.h2.symm s2'] at h
    exact e2X h
  · push Not at hI
    obtain ⟨p, hp, hpX⟩ := hI
    have II1 : ∃ q ∈ R v2 w4, q ∈ X := by
      by_contra hno
      push Not at hno
      have gX' : hd R v2 v1 ∈ X := (K.gsym S) ▸ K.gX
      rcases penext S.p9X hR hw4 K.h12.symm h3.symm w4v1.symm d02 d01.symm ev4 gX' (e3s ▸ e3X)
          hno (appVerts_of hR K.h1 hp) hpX with ⟨-, h⟩ | ⟨-, h⟩
      · have := dis hR K.h1 hw4 d02 w4b.symm d12 w4v1.symm hp (hd_mem hR hw4)
        rcases h with h | h
        · exact this.1 h
        · exact this.2 h
      · have := dis hR K.h1 hw4 d02 w4b.symm d12 w4v1.symm hp
          ((mem_rev hR hw4).1 (hd_mem hR hw4.symm))
        rcases h with h | h
        · exact this.1 h
        · exact this.2 h
    have L4 : ∀ q ∈ R v2 w4, q ∈ X → q = hd R w4 v2 := by
      intro q hq hqX
      by_contra hne
      obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq
      have hil : i + 1 < (R v2 w4).length := by
        by_contra hge
        apply hne
        rw [← hqi, ← getL hR hw4]
        congr 1; omega
      have hnd := (rung_ip hR hw4).2.1
      have hL2h : (R b v2 ++ (R v2 w4).take (i + 1)).head? = some (hd R b v2) := by
        rw [head_app (rung_ne hR K.h2)]; exact hd_head hR K.h2
      have ip2 : IsInducedPath G (R b v2 ++ (R v2 w4).take (i + 1)) :=
        ip_K2 hR K.h2 hw4 w4b (Nat.succ_pos i)
      have hA2 : ∀ z ∈ R b v2 ++ (R v2 w4).take (i + 1), z ∈ appVerts J R := by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact appVerts_of hR K.h2 hz
        · exact appVerts_of hR hw4 (List.mem_of_mem_take hz)
      have hX2 : ∃ z ∈ R b v2 ++ (R v2 w4).take (i + 1), z ∈ X :=
        ⟨q, List.mem_append_right _ (List.mem_take_iff_getElem.2
          ⟨i, lt_min (Nat.lt_succ_self i) hi, hqi⟩), hqX⟩
      have t12 : SPGT.S61f.TrackPair G (R b v1) (R b v2 ++ (R v2 w4).take (i + 1)) := by
        apply tp_symm
        refine tp_app (rung_ne hR K.h2)
          (tp_star hR K.h2 K.h1 d12.symm (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
          (hh_star hR K.h2 K.h1 d12.symm)
        intro r hr s hs
        exact dis hR hw4 K.h1 d02.symm d12.symm w4b w4v1 (List.mem_of_mem_take hr) hs
      have t13 : SPGT.S61f.TrackPair G (R b v1) (R b w4) :=
        tp_star hR K.h1 h3 w4v1.symm (fun p hp => hp) (fun q hq => hq) rfl rfl
      have t23 : SPGT.S61f.TrackPair G (R b v2 ++ (R v2 w4).take (i + 1)) (R b w4) := by
        refine tp_app (rung_ne hR K.h2)
          (tp_star hR K.h2 h3 w4v2.symm (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
          (hh_star hR K.h2 h3 w4v2.symm)
        intro r hr s hs
        have rm := List.mem_of_mem_take hr
        have hne' : s(v2, w4) ≠ s(b, w4) := sne (Or.inl d02.symm) (Or.inl w4v2.symm)
        refine ⟨ne_of_rungs hR hw4 h3 hne' rm hs, ?_⟩
        intro ha
        obtain ⟨t, ht1, ht2, hrN, -⟩ := adj_cross hR hw4 h3 hne' rm hs ha
        rcases inc hR hw4 rm hrN with ⟨e, -⟩ | ⟨-, e⟩
        · rw [e] at ht2
          rcases ht2 with e' | e'
          · exact d02 e'.symm
          · exact w4v2 e'.symm
        · exact take_not_last hnd hil hr (by rw [e]; exact hd_last hR hw4)
      rcases c10w S.p9X (hd_head hR K.h1) hL2h (hd_head hR h3) (rung_ip hR K.h1) ip2
        (rung_ip hR h3) (fun z hz => appVerts_of hR K.h1 hz) hA2
        (fun z hz => appVerts_of hR h3 hz) ⟨p, hp, hpX⟩ hX2 ⟨hd R b w4, hd_mem hR h3, e3X⟩
        t12 t13 t23 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact e1X h
      · exact e1X h
      · exact e2X h
    have L1 : ∀ q ∈ R b v1, q ∈ X → q = hd R v1 b := by
      intro q hq hqX
      by_contra hne
      obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq
      have hil : i + 1 < (R b v1).length := by
        by_contra hge
        apply hne
        rw [← hqi, ← getL hR K.h1]
        congr 1; omega
      have hnd := (rung_ip hR K.h1).2.1
      have hL1h : (R b v2 ++ (R v2 v1).take 1).head? = some (hd R b v2) := by
        rw [head_app (rung_ne hR K.h2)]; exact hd_head hR K.h2
      have ip1 : IsInducedPath G (R b v2 ++ (R v2 v1).take 1) :=
        ip_K2 hR K.h2 K.h12.symm d01.symm one_pos
      have hA1 : ∀ z ∈ R b v2 ++ (R v2 v1).take 1, z ∈ appVerts J R := by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact appVerts_of hR K.h2 hz
        · exact appVerts_of hR K.h12.symm (List.mem_of_mem_take hz)
      have hX1 : ∃ z ∈ R b v2 ++ (R v2 v1).take 1, z ∈ X :=
        ⟨hd R v2 v1, List.mem_append_right _ (by rw [take1 hR K.h12.symm]; simp),
          (K.gsym S) ▸ K.gX⟩
      have hL2h : ((R b v1).take (i + 1)).head? = some (hd R b v1) := by
        rw [take_head (Nat.succ_pos i)]; exact hd_head hR K.h1
      have hX2 : ∃ z ∈ (R b v1).take (i + 1), z ∈ X :=
        ⟨q, List.mem_take_iff_getElem.2 ⟨i, lt_min (Nat.lt_succ_self i) hi, hqi⟩, hqX⟩
      have t12 : SPGT.S61f.TrackPair G (R b v2 ++ (R v2 v1).take 1) ((R b v1).take (i + 1)) := by
        refine tp_app (rung_ne hR K.h2)
          (tp_star hR K.h2 K.h1 d12.symm (fun p hp => hp) (fun q hq => List.mem_of_mem_take hq)
            rfl (take_head (Nat.succ_pos i))) ?_ ?_
        · intro r hr s hs
          have rm := List.mem_of_mem_take hr
          have sm := List.mem_of_mem_take hs
          have hne' : s(v2, v1) ≠ s(b, v1) := sne (Or.inl d02.symm) (Or.inl d12.symm)
          refine ⟨ne_of_rungs hR K.h12.symm K.h1 hne' rm sm, ?_⟩
          intro ha
          obtain ⟨t, ht1, ht2, -, hsN⟩ := adj_cross hR K.h12.symm K.h1 hne' rm sm ha
          rcases inc hR K.h1 sm hsN with ⟨e, -⟩ | ⟨-, e⟩
          · rw [e] at ht1
            rcases ht1 with e' | e'
            · exact d02 e'
            · exact d01 e'
          · exact take_not_last hnd hil hs (by rw [e]; exact hd_last hR K.h1)
        · intro p q hp hq
          rw [take_head (Nat.succ_pos i)] at hq
          exact hh_star hR K.h2 K.h1 d12.symm p q hp hq
      have t13 : SPGT.S61f.TrackPair G (R b v2 ++ (R v2 v1).take 1) (R b w4) := by
        refine tp_app (rung_ne hR K.h2)
          (tp_star hR K.h2 h3 w4v2.symm (fun p hp => hp) (fun q hq => hq) rfl rfl) ?_
          (hh_star hR K.h2 h3 w4v2.symm)
        intro r hr s hs
        exact dis hR K.h12.symm h3 d02.symm w4v2.symm d01.symm w4v1.symm
          (List.mem_of_mem_take hr) hs
      have t23 : SPGT.S61f.TrackPair G ((R b v1).take (i + 1)) (R b w4) :=
        tp_star hR K.h1 h3 w4v1.symm (fun p hp => List.mem_of_mem_take hp) (fun q hq => hq)
          (take_head (Nat.succ_pos i)) rfl
      rcases c10w S.p9X hL1h hL2h (hd_head hR h3) ip1
        (ip_take (rung_ip hR K.h1) (Nat.succ_pos i)) (rung_ip hR h3) hA1
        (fun z hz => appVerts_of hR K.h1 (List.mem_of_mem_take hz))
        (fun z hz => appVerts_of hR h3 hz) hX1 hX2 ⟨hd R b w4, hd_mem hR h3, e3X⟩
        t12 t13 t23 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact e2X h
      · exact e2X h
      · exact e1X h
    have odd5 : Odd (R v1 w4).length := by
      have := par3 hR K.h1 h14 h3
      rw [s3] at this
      obtain ⟨m, hm⟩ := this
      obtain ⟨k, hk⟩ := K.hev
      exact ⟨m - k - 1, by omega⟩
    by_cases s5 : (R v1 w4).length = 1
    swap
    · refine Or.inl ⟨hK, v1, w4, h14, odd5, ?_⟩
      obtain ⟨k, hk⟩ := odd5
      omega
    have hl1X : hd R v1 b ∈ X := (L1 p hp hpX) ▸ hpX
    have len1 : (R b v1).length = 2 := by
      by_contra hne
      have h4 : 4 ≤ (R b v1).length := by obtain ⟨k, hk⟩ := K.hev; omega
      have hnd := (rung_ip hR K.h1).2.1
      obtain ⟨q, hq, hqb, hqv1, hEA⟩ := penrung S.p9A hR K.h1 K.hev h4 (Or.inr K.e1A)
        (Or.inl hl1X) (by
          intro r hr
          obtain ⟨rm, rh, rl⟩ := (mem_interior hnd).1 hr
          rintro (hrX | hrA)
          · apply rl; rw [L1 r rm hrX]; exact hd_last hR K.h1
          · have ha := S.c8 _ _ (appVerts_of hR K.h1 rm) (hd_app hR K.h2) hrA K.e2B
            have hne' : s(b, v1) ≠ s(b, v2) := sne (Or.inr d12) (Or.inl d02)
            obtain ⟨t, ht1, ht2, hrN, -⟩ := adj_cross hR K.h1 K.h2 hne' rm (hd_mem hR K.h2) ha
            rcases inc hR K.h1 rm hrN with ⟨-, e⟩ | ⟨e, -⟩
            · apply rh; rw [e]; exact hd_head hR K.h1
            · rw [e] at ht2
              rcases ht2 with e' | e'
              · exact d01 e'.symm
              · exact d12 e') (hd_app hR h3) (Or.inl e3X)
      have hne' : s(b, w4) ≠ s(b, v1) := sne (Or.inr w4v1) (Or.inl d01)
      rcases hEA with e | ha
      · exact ne_of_rungs hR h3 K.h1 hne' (hd_mem hR h3) hq e
      · obtain ⟨t, ht1, ht2, -, hqN⟩ := adj_cross hR h3 K.h1 hne' (hd_mem hR h3) hq ha
        rcases ht1 with e | e
        · rw [e] at hqN; exact hqb hqN
        · rw [e] at ht2
          rcases ht2 with e' | e'
          · exact w4b e'
          · exact w4v1 e'
    obtain ⟨q4, hq4, hq4X⟩ := II1
    have hl4X : hd R w4 v2 ∈ X := (L4 q4 hq4 hq4X) ▸ hq4X
    have len4 : (R v2 w4).length = 2 := by
      by_contra hne
      have h4 : 4 ≤ (R v2 w4).length := by obtain ⟨k, hk⟩ := ev4; omega
      have hnd := (rung_ip hR hw4).2.1
      obtain ⟨q, hq, hqv2, hqw4, hEA⟩ := penrung S.p9A hR hw4 ev4 h4 (Or.inr e4A)
        (Or.inl hl4X) (by
          intro r hr
          obtain ⟨rm, rh, rl⟩ := (mem_interior hnd).1 hr
          rintro (hrX | hrA)
          · apply rl; rw [L4 r rm hrX]; exact hd_last hR hw4
          · have ha := S.c8 _ _ (appVerts_of hR hw4 rm) (hd_app hR K.h2) hrA K.e2B
            have hne' : s(v2, w4) ≠ s(b, v2) := sne (Or.inl d02.symm) (Or.inr w4b)
            obtain ⟨t, ht1, ht2, hrN, -⟩ := adj_cross hR hw4 K.h2 hne' rm (hd_mem hR K.h2) ha
            rcases inc hR hw4 rm hrN with ⟨-, e⟩ | ⟨e, -⟩
            · apply rh; rw [e]; exact hd_head hR hw4
            · rw [e] at ht2
              rcases ht2 with e' | e'
              · exact w4b e'
              · exact w4v2 e') (hd_app hR h3) (Or.inl e3X)
      have hne' : s(b, w4) ≠ s(v2, w4) := sne (Or.inl d02) (Or.inl w4b.symm)
      rcases hEA with e | ha
      · exact ne_of_rungs hR h3 hw4 hne' (hd_mem hR h3) hq e
      · obtain ⟨t, ht1, ht2, -, hqN⟩ := adj_cross hR h3 hw4 hne' (hd_mem hR h3) hq ha
        rcases ht1 with e | e
        · rw [e] at ht2
          rcases ht2 with e' | e'
          · exact d02 e'
          · exact w4b e'.symm
        · rw [e] at hqN; exact hqw4 hqN
    obtain ⟨pp, rr, hPe⟩ := List.length_eq_two.1 len4
    obtain ⟨ss, qq, hMe⟩ := List.length_eq_two.1 len1
    have s21 : (R v2 v1).length = 1 := by rw [len_symm hR K.h12]; exact K.gs
    refine Or.inr (Or.inl ⟨hK, ncard8 hR hK d02 d01 w4b.symm d12.symm w4v2.symm w4v1.symm
      (single_R hR K.h2 s2) (single_R hR K.h12.symm s21) (single_R hR h14 s5)
      (single_R hR h3.symm s3') hPe hMe⟩)
end M
end SPGT.S61J
open StrongPerfectGraph.Main SPGT SPGT.S61 SPGT.S61L
namespace SPGT.S61J
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem ws_tail {V : Type*} {G : SimpleGraph V} {Q : List V} :
    Ycomp G Q ∪ Xone G Q = {x | IsCompleteTo G x {y | y ∈ Q.tail}} := by
  ext x
  simp only [Ycomp, Xone, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (h | h)
    · intro y hy; exact h y (List.mem_of_mem_tail hy)
    · exact h.1
  · intro h
    by_cases hc : IsCompleteTo G x {y | y ∈ Q}
    · exact Or.inl hc
    · exact Or.inr ⟨h, hc⟩
theorem ws_drop {V : Type*} {G : SimpleGraph V} {Q : List V} :
    Ycomp G Q ∪ Xtwo G Q = {x | IsCompleteTo G x {y | y ∈ Q.dropLast}} := by
  ext x
  simp only [Ycomp, Xtwo, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (h | h)
    · intro y hy; exact h y (List.mem_of_mem_dropLast hy)
    · exact h.1
  · intro h
    by_cases hc : IsCompleteTo G x {y | y ∈ Q}
    · exact Or.inl hc
    · exact Or.inr ⟨h, hc⟩
theorem ctxOf {W V : Type*} [Fintype W] [DecidableEq W] [Inhabited V] {G : SimpleGraph V}
    {J : SimpleGraph W} {R : W → W → List V} (Y : Set V) {Q : List V}
    (hS : SPGT.S61f.CoreSetting G J R Y Q) : Ctx G J R (Ycomp G Q) (Xone G Q) (Xtwo G Q) := by
  obtain ⟨hG, hJ, hR, hQ, hQ2, hYQ, hmaj, hns, hs1, hs2, hev, h8, h9⟩ := hS
  have hY : Y = {y | y ∈ Q} := Set.ext hYQ
  subst hY
  refine
    { app := hR
      conn := hJ
      satA := ?_
      satB := ?_
      XA := fun z hz h => h.2 hz
      XB := fun z hz h => h.2 hz
      AB := fun z ha hb => xone_ne_xtwo hQ hQ2 ha hb rfl
      c8 := fun a b ha hb haA hbB => h8 a ha b hb haA.1 haA.2 hbB.1 hbB.2
      p9X := ?_
      p9A := ?_
      p9B := ?_ }
  · intro u v w huv huw hvw
    by_contra hno
    push Not at hno
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hno
    apply hvw
    apply sat_use hR hs1 huv huw (hd_head hR huv) (hd_head hR huw)
    · intro h
      have : hd R u v ∈ Ycomp G Q ∪ Xone G Q := by rw [ws_tail]; exact h
      rcases this with h | h
      · exact a1 h
      · exact a2 h
    · intro h
      have : hd R u w ∈ Ycomp G Q ∪ Xone G Q := by rw [ws_tail]; exact h
      rcases this with h | h
      · exact b1 h
      · exact b2 h
  · intro u v w huv huw hvw
    by_contra hno
    push Not at hno
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hno
    apply hvw
    apply sat_use hR hs2 huv huw (hd_head hR huv) (hd_head hR huw)
    · intro h
      have : hd R u v ∈ Ycomp G Q ∪ Xtwo G Q := by rw [ws_drop]; exact h
      rcases this with h | h
      · exact a1 h
      · exact a2 h
    · intro h
      have : hd R u w ∈ Ycomp G Q ∪ Xtwo G Q := by rw [ws_drop]; exact h
      rcases this with h | h
      · exact b1 h
      · exact b2 h
  · intro P hP hPA h4 hev' hh hl hint f hf hfW
    exact h9 {y | y ∈ Q} (Or.inl rfl) P hP hPA h4 hev' hh hl hint f hf hfW
  · rw [ws_tail]
    intro P hP hPA h4 hev' hh hl hint f hf hfW
    exact h9 _ (Or.inr (Or.inl rfl)) P hP hPA h4 hev' hh hl hint f hf hfW
  · rw [ws_drop]
    intro P hP hPA h4 hev' hh hl hint f hf hfW
    exact h9 _ (Or.inr (Or.inr rfl)) P hP hPA h4 hev' hh hl hint f hf hfW
theorem c13_proof {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Y : Set V) (Q : List V)
    (hS : SPGT.S61f.CoreSetting G J R Y Q)
    (b v₁ v₂ : W) (hb₁ : J.Adj b v₁) (hb₂ : J.Adj b v₂) (hv : v₁ ≠ v₂)
    (he₁ : ∃ e, (R b v₁).head? = some e ∧ e ∈ SPGT.S61.Xone G Q)
    (he₂ : ∃ e, (R b v₂).head? = some e ∧ e ∈ SPGT.S61.Xtwo G Q)
    (h₁₂ : J.Adj v₁ v₂) (g : V) (hg : R v₁ v₂ = [g]) (hgX : g ∈ SPGT.S61.Ycomp G Q) :
    SPGT.S61f.CoreOut G J R Y Q := by
  haveI : Inhabited V := ⟨g⟩
  have hY : Y = {y | y ∈ Q} := Set.ext hS.2.2.2.2.2.1
  have S := ctxOf Y hS
  have hR := hS.2.2.1
  obtain ⟨e1, he1, e1A⟩ := he₁
  obtain ⟨e2, he2, e2B⟩ := he₂
  have E1 : hd R b v₁ = e1 := Option.some_inj.1 ((hd_head hR hb₁).symm.trans he1)
  have E2 : hd R b v₂ = e2 := Option.some_inj.1 ((hd_head hR hb₂).symm.trans he2)
  have gs : (R v₁ v₂).length = 1 := by rw [hg]; rfl
  have G1 : hd R v₁ v₂ = g := by
    have := hd_head hR h₁₂
    rw [hg] at this
    exact (Option.some_inj.1 this).symm
  have out : Out3 J R (Ycomp G Q) := by
    have hp := par3 hR hb₁ h₁₂ hb₂
    rw [gs] at hp
    rcases Nat.even_or_odd (R b v₁).length with h | h
    · exact main S ⟨hb₁, hb₂, h₁₂, by rw [E1]; exact e1A, by rw [E2]; exact e2B, gs,
        by rw [G1]; exact hgX, h⟩
    · have h2 : Even (R b v₂).length := by
        obtain ⟨m, hm⟩ := hp
        obtain ⟨k, hk⟩ := h
        exact ⟨m - k - 1, by omega⟩
      have gs' : (R v₂ v₁).length = 1 := by rw [len_symm hR h₁₂]; exact gs
      have G2 : hd R v₂ v₁ = g := by rw [← G1]; exact (single_eq hR h₁₂ gs).symm
      exact main S.swap ⟨hb₂, hb₁, h₁₂.symm, by rw [E2]; exact e2B, by rw [E1]; exact e1A, gs',
        by rw [G2]; exact hgX, h2⟩
  subst hY
  rcases out with ⟨hK, h⟩ | ⟨hK, h⟩ | ⟨hK, h⟩
  · exact Or.inl ⟨Or.inr hK, h⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hK, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hK, h⟩)))
end SPGT.S61J
open StrongPerfectGraph.Main SPGT
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Y : Set V) (Q : List V)
    (hS : SPGT.S61f.CoreSetting G J R Y Q)
    (b v₁ v₂ : W) (hb₁ : J.Adj b v₁) (hb₂ : J.Adj b v₂) (hv : v₁ ≠ v₂)
    (he₁ : ∃ e, (R b v₁).head? = some e ∧ e ∈ SPGT.S61.Xone G Q)
    (he₂ : ∃ e, (R b v₂).head? = some e ∧ e ∈ SPGT.S61.Xtwo G Q)
    (h₁₂ : J.Adj v₁ v₂) (g : V) (hg : R v₁ v₂ = [g]) (hgX : g ∈ SPGT.S61.Ycomp G Q) :
    SPGT.S61f.CoreOut G J R Y Q :=
  SPGT.S61J.c13_proof G J R Y Q hS b v₁ v₂ hb₁ hb₂ hv he₁ he₂ h₁₂ g hg hgX
