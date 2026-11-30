-- Prove2me | solution 1 for SPGT.S61.claim1c
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:05:44.820835+00:00
-- url     : https://prove2.me/submissions/944870cc-b8a0-4ba8-b99e-a0a585eb2487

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
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hC : Config1 G J R Q) : Out45 G J R {y | y ∈ Q} :=
  SPGT.S61L.claim1c_proof G J R Q hS hC
