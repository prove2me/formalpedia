-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_c12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:52.991834+00:00
-- url     : https://prove2.me/submissions/83fd8fe2-2167-4c60-8325-39d5fb13da30

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Theorems.hex_49.hex_b6.Thm_SPGT_S58_lemma_6_1_c10
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace SPGT.S61iL
open StrongPerfectGraph
section basics
variable {V : Type*} {G : SimpleGraph V}
theorem lt_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : t < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
theorem mem_of_get {l : List V} {t : ℕ} {y : V} (h : l[t]? = some y) : y ∈ l :=
  List.mem_of_getElem? h
theorem nd_idx {l : List V} (hnd : l.Nodup) {a b : ℕ} {y : V} (ha : l[a]? = some y)
    (hb : l[b]? = some y) : a = b :=
  (List.getElem?_inj (lt_of_get ha) hnd).1 (ha.trans hb.symm)
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {a b : ℕ} {y z : V}
    (ha : p[a]? = some y) (hb : p[b]? = some z) : G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a) := by
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  rw [List.getElem?_eq_getElem hal] at ha
  rw [List.getElem?_eq_getElem hbl] at hb
  have := hp.2.2 ⟨a, hal⟩ ⟨b, hbl⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp ha, ← Option.some_inj.mp hb]
  exact this
theorem ip_of {G : SimpleGraph V} {p : List V} (hne : p ≠ []) (hnd : p.Nodup)
    (h : ∀ a b y z, p[a]? = some y → p[b]? = some z → (G.Adj y z ↔ (a + 1 = b ∨ b + 1 = a))) :
    Main.IsInducedPath G p := by
  refine ⟨hne, hnd, fun x y => ?_⟩
  simp only [List.get_eq_getElem]
  exact h x y _ _ (List.getElem?_eq_getElem x.2) (List.getElem?_eq_getElem y.2)
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ} (hn : 1 ≤ n) :
    Main.IsInducedPath G (p.take n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.take_sublist _ _)) ?_
  · intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · exact hp.1 h
  · intro a b y z ha hb
    rw [List.getElem?_take] at ha hb
    split_ifs at ha hb
    exact ip_adj hp ha hb
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) {n : ℕ}
    (hn : n < p.length) : Main.IsInducedPath G (p.drop n) := by
  refine ip_of ?_ (hp.2.1.sublist (List.drop_sublist _ _)) ?_
  · intro h
    rw [List.drop_eq_nil_iff] at h
    omega
  · intro a b y z ha hb
    rw [List.getElem?_drop] at ha hb
    rw [ip_adj hp ha hb]
    omega
theorem ip_rev {G : SimpleGraph V} {p : List V} (hp : Main.IsInducedPath G p) :
    Main.IsInducedPath G p.reverse := by
  refine ip_of (by simpa using hp.1) (List.nodup_reverse.2 hp.2.1) ?_
  intro a b y z ha hb
  have hal := lt_of_get ha
  have hbl := lt_of_get hb
  simp only [List.length_reverse] at hal hbl
  rw [List.getElem?_reverse hal] at ha
  rw [List.getElem?_reverse hbl] at hb
  rw [ip_adj hp ha hb]
  omega
theorem ip_tail {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    (hne : p ≠ []) : Main.IsInducedPath G p := by
  have := ip_drop hp (n := 1) (by simp; exact List.length_pos_iff.2 hne)
  simpa using this
theorem ip_head_adj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : p.head? = some x) : G.Adj v x := by
  rw [List.head?_eq_getElem?] at hx
  exact (ip_adj hp (a := 0) (b := 1) (by simp) (by simpa using hx)).2 (Or.inl rfl)
theorem ip_head_nadj {G : SimpleGraph V} {v : V} {p : List V} (hp : Main.IsInducedPath G (v :: p))
    {x : V} (hx : x ∈ p) (hx' : p.head? ≠ some x) : ¬ G.Adj v x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [ip_adj hp (a := 0) (b := i + 1) (by simp) (by simp [List.getElem?_eq_getElem hi])]
  intro h
  rcases h with h | h
  · apply hx'
    have : i = 0 := by omega
    subst this
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
  · omega
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : Main.IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    Main.IsInducedPath G (w :: l) := by
  refine ip_of (by simp) (List.nodup_cons.2 ⟨hw, h.2.1⟩) ?_
  intro a b y z ha hb
  rcases a with _ | a <;> rcases b with _ | b
  · simp at ha hb; subst ha; subst hb; simp
  · simp at ha hb; subst ha
    rw [hadj z (mem_of_get hb), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 hb h0
      omega
    · intro h0
      have : b = 0 := by omega
      subst this; exact hb
  · simp at ha hb; subst hb
    rw [G.adj_comm, hadj y (mem_of_get ha), List.head?_eq_getElem?]
    constructor
    · intro h0
      have := nd_idx h.2.1 ha h0
      omega
    · intro h0
      have : a = 0 := by omega
      subst this; exact ha
  · simp at ha hb
    rw [ip_adj h ha hb]
    omega
theorem two_le_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hne : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hne
  · simp
theorem ip_snoc {l : List V} {w : V} (h : Main.IsInducedPath G l) (hw : w ∉ l)
    (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) : Main.IsInducedPath G (l ++ [w]) := by
  have := ip_rev (ip_cons (ip_rev h) (by simpa using hw) (fun x hx => by
    rw [List.head?_reverse, G.adj_comm]; exact hadj x (List.mem_reverse.1 hx)))
  simpa using this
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
end basics
section app
open StrongPerfectGraph.Main SPGT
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
theorem sat_use (hR : IsAppearance J G R) {X : Set V} (hs : Saturates J (appS R) (appN J R) X)
    {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w) {x y : V} (hx : (R u v).head? = some x)
    (hy : (R u w).head? = some y) (hxX : x ∉ X) (hyX : y ∉ X) : v = w := by
  apply hs u v w huv huw
  · intro hsub; exact hxX (hsub ⟨headN hR huv hx, mem_of_head hx⟩)
  · intro hsub; exact hyX (hsub ⟨headN hR huw hy, mem_of_head hy⟩)
theorem side (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {i : ℕ} {x : V}
    (hx : (R u v)[i]? = some x) {y : V} (hy : y ∈ appVerts J R) (hxy : G.Adj x y) :
    ((∃ j, j + 1 = i ∧ (R u v)[j]? = some y) ∨ (i = 0 ∧ y ∈ appN J R u)) ∨
    ((R u v)[i + 1]? = some y ∨ (i + 1 = (R u v).length ∧ y ∈ appN J R v)) := by
  obtain ⟨c, d, hcd, hyc⟩ := hy
  have hxm := mem_of_get hx
  by_cases hs : s(u, v) = s(c, d)
  · have hyuv : y ∈ R u v := by
      rcases sym2_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2] at hyc; exact hyc
      · rw [← h1, ← h2] at hyc; exact (mem_rev hR huv).1 hyc
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hyuv
    rcases (ip_adj (rung_ip hR huv) hx hk).1 hxy with h | h
    · right; left; rw [h]; exact hk
    · left; left; exact ⟨k, h, hk⟩
  · obtain ⟨t, ht1, -, hxN, hyN⟩ := adj_cross hR huv hcd hs hxm hyc hxy
    rcases ht1 with rfl | rfl
    · left; right
      refine ⟨?_, hyN⟩
      have := (memN hR huv hxm).1 hxN
      rw [List.head?_eq_getElem?] at this
      exact nd_idx (rung_ip hR huv).2.1 hx this
    · right; right
      refine ⟨?_, hyN⟩
      have h1 := (memN' hR huv hxm).1 hxN
      rw [List.getLast?_eq_getElem?] at h1
      have h2 := nd_idx (rung_ip hR huv).2.1 hx h1
      have h3 := lt_of_get hx; omega
theorem lft_lft (hR : IsAppearance J G R) {u v : W} {i : ℕ} {y z : V}
    (hy : (∃ j, j + 1 = i ∧ (R u v)[j]? = some y) ∨ (i = 0 ∧ y ∈ appN J R u))
    (hz : (∃ j, j + 1 = i ∧ (R u v)[j]? = some z) ∨ (i = 0 ∧ z ∈ appN J R u)) (hyz : y ≠ z) :
    G.Adj y z := by
  rcases hy with ⟨j, hj, hjy⟩ | ⟨hi, hyN⟩ <;> rcases hz with ⟨k, hk, hkz⟩ | ⟨hi', hzN⟩
  · have : j = k := by omega
    subst this; rw [hjy] at hkz; exact absurd (Option.some_inj.1 hkz) hyz
  · omega
  · omega
  · exact adjN hR hyN hzN hyz
theorem rgt_rgt (hR : IsAppearance J G R) {u v : W} {i : ℕ} {y z : V}
    (hy : (R u v)[i + 1]? = some y ∨ (i + 1 = (R u v).length ∧ y ∈ appN J R v))
    (hz : (R u v)[i + 1]? = some z ∨ (i + 1 = (R u v).length ∧ z ∈ appN J R v)) (hyz : y ≠ z) :
    G.Adj y z := by
  rcases hy with hy | ⟨hi, hyN⟩ <;> rcases hz with hz | ⟨hi', hzN⟩
  · rw [hy] at hz; exact absurd (Option.some_inj.1 hz) hyz
  · have := lt_of_get hy; omega
  · have := lt_of_get hz; omega
  · exact adjN hR hyN hzN hyz
theorem claw (hR : IsAppearance J G R) {x : V} (hx : x ∈ appVerts J R) {y1 y2 y3 : V}
    (h1 : y1 ∈ appVerts J R) (h2 : y2 ∈ appVerts J R) (h3 : y3 ∈ appVerts J R)
    (a1 : G.Adj x y1) (a2 : G.Adj x y2) (a3 : G.Adj x y3) (n12 : y1 ≠ y2) (n13 : y1 ≠ y3)
    (n23 : y2 ≠ y3) : G.Adj y1 y2 ∨ G.Adj y1 y3 ∨ G.Adj y2 y3 := by
  obtain ⟨u, v, huv, hxm⟩ := hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxm
  rcases side hR huv hi h1 a1 with s1 | s1 <;> rcases side hR huv hi h2 a2 with s2 | s2 <;>
    rcases side hR huv hi h3 a3 with s3 | s3
  · exact Or.inl (lft_lft hR s1 s2 n12)
  · exact Or.inl (lft_lft hR s1 s2 n12)
  · exact Or.inr (Or.inl (lft_lft hR s1 s3 n13))
  · exact Or.inr (Or.inr (rgt_rgt hR s2 s3 n23))
  · exact Or.inr (Or.inr (lft_lft hR s2 s3 n23))
  · exact Or.inr (Or.inl (rgt_rgt hR s1 s3 n13))
  · exact Or.inl (rgt_rgt hR s1 s2 n12)
  · exact Or.inl (rgt_rgt hR s1 s2 n12)
theorem mixed (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {i : ℕ} {x y z : V}
    (hx : (R u v)[i]? = some x)
    (hy : (∃ j, j + 1 = i ∧ (R u v)[j]? = some y) ∨ (i = 0 ∧ y ∈ appN J R u))
    (hz : (R u v)[i + 1]? = some z ∨ (i + 1 = (R u v).length ∧ z ∈ appN J R v))
    (hyx : y ≠ x) (hzx : z ≠ x) (hyz : G.Adj y z) : False := by
  have hip := rung_ip hR huv
  have hnd := hip.2.1
  have hlen := lt_of_get hx
  rcases hy with ⟨j, hj, hjy⟩ | ⟨hi0, hyN⟩ <;> rcases hz with hz | ⟨hil, hzN⟩
  · rw [ip_adj hip hjy hz] at hyz; omega
  · obtain ⟨w, hvw, hzh⟩ := hzN
    by_cases hwu : w = u
    · rw [hwu] at hzh
      rw [rev hR huv, List.head?_reverse, List.getLast?_eq_getElem?,
        show (R u v).length - 1 = i by omega, hx] at hzh
      exact hzx (Option.some_inj.1 hzh).symm
    · have hs : s(u, v) ≠ s(v, w) := by
        intro he; rcases sym2_cases he with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact huv.ne h1
        · exact hwu h1.symm
      obtain ⟨t, ht1, ht2, hyN, -⟩ :=
        adj_cross hR huv hvw hs (mem_of_get hjy) (mem_of_head hzh) hyz
      have htv : t = v := by
        rcases ht1 with h | h
        · rcases ht2 with h' | h'
          · exact absurd (h.symm.trans h') huv.ne
          · exact absurd (h'.symm.trans h) hwu
        · exact h
      rw [htv] at hyN
      have h1 := (memN' hR huv (mem_of_get hjy)).1 hyN
      rw [List.getLast?_eq_getElem?] at h1
      have h2 := nd_idx hnd hjy h1
      omega
  · obtain ⟨w, huw, hyh⟩ := hyN
    by_cases hwv : w = v
    · rw [hwv, List.head?_eq_getElem?, ← hi0, hx] at hyh
      exact hyx (Option.some_inj.1 hyh).symm
    · have hs : s(u, v) ≠ s(u, w) := by
        intro he; rcases sym2_cases he with ⟨-, h1⟩ | ⟨-, h1⟩
        · exact hwv h1.symm
        · exact huv.ne h1.symm
      obtain ⟨t, ht1, ht2, hzN, -⟩ :=
        adj_cross hR huv huw hs (mem_of_get hz) (mem_of_head hyh) hyz.symm
      have htu : t = u := by
        rcases ht1 with h | h
        · exact h
        · rcases ht2 with h' | h'
          · exact absurd (h.symm.trans h') huv.ne.symm
          · exact absurd (h'.symm.trans h) hwv
      rw [htu] at hzN
      have h1 := (memN hR huv (mem_of_get hz)).1 hzN
      rw [List.head?_eq_getElem?] at h1
      have h2 := nd_idx hnd hz h1
      omega
  · obtain ⟨c, huc, hyh⟩ := hyN
    obtain ⟨d, hvd, hzh⟩ := hzN
    have hcv : c ≠ v := by
      intro hc; rw [hc, List.head?_eq_getElem?, ← hi0, hx] at hyh
      exact hyx (Option.some_inj.1 hyh).symm
    have hdu : d ≠ u := by
      intro hd
      rw [hd, rev hR huv, List.head?_reverse, List.getLast?_eq_getElem?,
        show (R u v).length - 1 = i by omega, hx] at hzh
      exact hzx (Option.some_inj.1 hzh).symm
    have hs : s(u, c) ≠ s(v, d) := by
      intro he; rcases sym2_cases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact huv.ne h1
      · exact hdu h1.symm
    obtain ⟨t, ht1, ht2, hyN, hzN⟩ :=
      adj_cross hR huc hvd hs (mem_of_head hyh) (mem_of_head hzh) hyz
    have htc : t = c ∧ t = d := by
      rcases ht1 with h | h
      · rcases ht2 with h' | h'
        · exact absurd (h.symm.trans h') huv.ne
        · exact absurd (h'.symm.trans h) hdu
      · rcases ht2 with h' | h'
        · exact absurd (h.symm.trans h') hcv
        · exact ⟨h, h'⟩
    obtain ⟨e1, e2⟩ := htc
    rw [e1] at hyN hzN
    have hdc : d = c := e2.symm.trans e1
    rw [hdc] at hvd hzh
    have q1 := single_of_N hR huc hyh hyN
    have q2 := single_of_N hR hvd hzh hzN
    exact col_tri hR huv huc hvd.symm (by omega) (by rw [q1]; rfl)
      (by rw [rev hR hvd, q2]; rfl)
theorem tri (hR : IsAppearance J G R) {x y z : V} (hx : x ∈ appVerts J R)
    (hy : y ∈ appVerts J R) (hz : z ∈ appVerts J R)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∃ t, x ∈ appN J R t ∧ y ∈ appN J R t ∧ z ∈ appN J R t := by
  obtain ⟨u, v, huv, hxm⟩ := hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxm
  rcases side hR huv hi hy hxy with sy | sy <;> rcases side hR huv hi hz hxz with sz | sz
  · rcases sy with ⟨j, hj, hjy⟩ | ⟨hi0, hyN⟩ <;> rcases sz with ⟨k, hk, hkz⟩ | ⟨hi0', hzN⟩
    · have : j = k := by omega
      subst this; rw [hjy] at hkz; exact absurd (Option.some_inj.1 hkz) hyz.ne
    · omega
    · omega
    · rw [hi0] at hi
      exact ⟨u, headN hR huv (by rw [List.head?_eq_getElem?]; exact hi), hyN, hzN⟩
  · exact (mixed hR huv hi sy sz hxy.ne.symm hxz.ne.symm hyz).elim
  · exact (mixed hR huv hi sz sy hxz.ne.symm hxy.ne.symm hyz.symm).elim
  · rcases sy with hy' | ⟨hil, hyN⟩ <;> rcases sz with hz' | ⟨hil', hzN⟩
    · rw [hy'] at hz'; exact absurd (Option.some_inj.1 hz') hyz.ne
    · have := lt_of_get hy'; omega
    · have := lt_of_get hz'; omega
    · refine ⟨v, lastN hR huv ?_, hyN, hzN⟩
      rw [List.getLast?_eq_getElem?, show (R u v).length - 1 = i by omega]; exact hi
theorem inter_eq (hR : IsAppearance J G R) {t t' : W} (htt : t ≠ t') {x y : V}
    (hx : x ∈ appN J R t) (hx' : x ∈ appN J R t') (hy : y ∈ appN J R t)
    (hy' : y ∈ appN J R t') : x = y := by
  obtain ⟨c, htc, hxh⟩ := hx
  obtain ⟨d, htd, hyh⟩ := hy
  have hc : t' = c := by
    rcases appN_end hR htc (mem_of_head hxh) hx' with h | h
    · exact absurd h.symm htt
    · exact h
  have hd : t' = d := by
    rcases appN_end hR htd (mem_of_head hyh) hy' with h | h
    · exact absurd h.symm htt
    · exact h
  rw [← hc] at hxh; rw [← hd] at hyh
  rw [hxh] at hyh; exact Option.some_inj.1 hyh
theorem sne {a b c d : W} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases h1 with h | h
    · exact h e1
    · exact h e2
  · rcases h2 with h | h
    · exact h e1
    · exact h e2
theorem ne_of_rungs (hR : IsAppearance J G R) {a b c d : W} (h1 : J.Adj a b) (h2 : J.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {x y : V} (hx : x ∈ R a b) (hy : y ∈ R c d) : x ≠ y := by
  rintro rfl
  exact hR.2.1 a b c d h1 h2 hne x hx hy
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
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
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
end app
section c12
open StrongPerfectGraph.Main SPGT
variable {W V : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} {G : SimpleGraph V}
  {R : W → W → List V}
theorem head_app {l l' : List V} (h : l ≠ []) : (l ++ l').head? = l.head? := by
  rcases l with _ | ⟨a, l⟩
  · exact absurd rfl h
  · simp
theorem head_cons {l : List V} {x : V} (h : l.head? = some x) : ∃ t, l = x :: t := by
  rcases l with _ | ⟨a, t⟩
  · simp at h
  · simp at h; exact ⟨t, by rw [h]⟩
theorem two_N (hR : IsAppearance J G R) {a c : W} (hac : a ≠ c) {x : V}
    (h1 : x ∈ appN J R a) (h2 : x ∈ appN J R c) : J.Adj a c ∧ R a c = [x] := by
  obtain ⟨w, haw, hh⟩ := h1
  rcases appN_end hR haw (mem_of_head hh) h2 with h | h
  · exact absurd h.symm hac
  · rw [← h] at haw hh
    exact ⟨haw, single_of_N hR haw hh h2⟩
theorem ext_ip (hR : IsAppearance J G R) {b v : W} (hbv : J.Adj b v) {g : V}
    (hg : g ∈ appN J R v) (hgB : g ∉ R b v) : IsInducedPath G (R b v ++ [g]) := by
  obtain ⟨w, hvw, hh⟩ := hg
  have hwb : w ≠ b := by
    intro h; rw [h] at hh; exact hgB ((mem_rev hR hbv).1 (mem_of_head hh))
  refine ip_snoc (rung_ip hR hbv) hgB ?_
  intro x hx
  constructor
  · intro hadj
    obtain ⟨t, ht1, ht2, hxN, -⟩ :=
      adj_cross hR hbv hvw (sne (Or.inl hbv.ne) (Or.inl hwb.symm)) hx (mem_of_head hh) hadj
    rcases ht1 with h | h
    · rcases ht2 with h' | h'
      · exact absurd (h.symm.trans h') hbv.ne
      · exact absurd (h'.symm.trans h) hwb
    · rw [h] at hxN; exact (memN' hR hbv hx).1 hxN
  · intro hl
    exact adjN hR (lastN hR hbv hl) ⟨w, hvw, hh⟩ (by rintro rfl; exact hgB hx)
theorem rung_vs_f (hR : IsAppearance J G R) {b v v' : W} (hbv : J.Adj b v) (hbv' : J.Adj b v')
    {x g : V} (hx : x ∈ R b v) (hg : g ∈ appN J R v') (hgB : g ∉ R b v')
    (hgn : g ∉ appN J R v) : x ≠ g ∧ ¬ G.Adj x g := by
  obtain ⟨w, hvw, hh⟩ := hg
  have hwb : w ≠ b := by
    intro h; rw [h] at hh; exact hgB ((mem_rev hR hbv').1 (mem_of_head hh))
  have hs : s(b, v) ≠ s(v', w) := sne (Or.inl hbv'.ne) (Or.inl hwb.symm)
  refine ⟨ne_of_rungs hR hbv hvw hs hx (mem_of_head hh), fun hadj => ?_⟩
  obtain ⟨t, ht1, ht2, -, hgN⟩ := adj_cross hR hbv hvw hs hx (mem_of_head hh) hadj
  rcases ht1 with h | h
  · rcases ht2 with h' | h'
    · exact hbv'.ne (h.symm.trans h')
    · exact hwb (h'.symm.trans h)
  · rw [h] at hgN; exact hgn hgN
theorem tp_ext (hR : IsAppearance J G R) {b v v' : W} (hbv : J.Adj b v) (hbv' : J.Adj b v')
    (hvv : v ≠ v') {L L' : List V}
    (hL : ∀ g ∈ L, g ∈ appN J R v ∧ g ∉ R b v ∧ g ∉ appN J R v')
    (hL' : ∀ g ∈ L', g ∈ appN J R v' ∧ g ∉ R b v' ∧ g ∉ appN J R v)
    (hc : ∀ g ∈ L, ∀ g' ∈ L', g ≠ g' ∧ ¬ G.Adj g g') :
    SPGT.S61f.TrackPair G (R b v ++ L) (R b v' ++ L') := by
  intro x hx z hz
  rw [head_app (rung_ne hR hbv), head_app (rung_ne hR hbv')]
  rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hz with hz | hz
  · exact ⟨ne_of_rungs hR hbv hbv' (sne (Or.inr hvv) (Or.inl hbv'.ne)) hx hz,
      hR.2.2.2.1 b v v' hbv hbv' hvv x hx z hz⟩
  · obtain ⟨h1, h2, h3⟩ := hL' z hz
    obtain ⟨n1, n2⟩ := rung_vs_f hR hbv hbv' hx h1 h2 h3
    exact ⟨n1, fun h => absurd h n2, fun h => absurd (mem_of_head h.2) h2⟩
  · obtain ⟨h1, h2, h3⟩ := hL x hx
    obtain ⟨n1, n2⟩ := rung_vs_f hR hbv' hbv hz h1 h2 h3
    exact ⟨n1.symm, fun h => absurd h.symm n2, fun h => absurd (mem_of_head h.1) h2⟩
  · obtain ⟨n1, n2⟩ := hc x hx z hz
    exact ⟨n1, fun h => absurd h n2, fun h => absurd (mem_of_head h.1) (hL x hx).2.1⟩
theorem tp_e3 (hR : IsAppearance J G R) {b v v3 : W} (hbv : J.Adj b v) (hb3 : J.Adj b v3)
    (hv3 : v ≠ v3) {e3 : V} (he3 : (R b v3).head? = some e3) {L : List V}
    (hL : ∀ g ∈ L, g ∉ R b v ∧ g ≠ e3 ∧ ¬ G.Adj g e3) :
    SPGT.S61f.TrackPair G (R b v ++ L) [e3] := by
  intro x hx z hz
  simp only [List.mem_singleton] at hz
  subst hz
  rw [head_app (rung_ne hR hbv)]
  rcases List.mem_append.1 hx with hx | hx
  · refine ⟨ne_of_rungs hR hbv hb3 (sne (Or.inr hv3) (Or.inl hb3.ne)) hx (mem_of_head he3), ?_⟩
    rw [hR.2.2.2.1 b v v3 hbv hb3 hv3 x hx z (mem_of_head he3)]
    simp [he3]
  · obtain ⟨n0, n1, n2⟩ := hL x hx
    exact ⟨n1, fun h => absurd h n2, fun h => absurd (mem_of_head h.1) n0⟩
theorem appN_app (hR : IsAppearance J G R) {v : W} {x : V} (h : x ∈ appN J R v) :
    x ∈ appVerts J R := by
  obtain ⟨d, hvd, -, hh⟩ := appN_mem hR h
  exact appVerts_of hR hvd (mem_of_head hh)
theorem c10app (hR : IsAppearance J G R) {X : Set V}
    (h9 : SPGT.S61f.PenultProp G (appVerts J R) X) {b v1 v2 v3 : W}
    (j1 : J.Adj b v1) (j2 : J.Adj b v2) (j3 : J.Adj b v3) (n12 : v1 ≠ v2) (n13 : v1 ≠ v3)
    (n23 : v2 ≠ v3) {e1 e2 e3 : V} (he1 : (R b v1).head? = some e1)
    (he2 : (R b v2).head? = some e2) (he3 : (R b v3).head? = some e3)
    (e1X : e1 ∉ X) (e2X : e2 ∉ X) (e3X : e3 ∈ X) {L1 L2 : List V}
    (hL1 : L1 = [] ∨ ∃ g, L1 = [g] ∧ g ∈ appN J R v1 ∧ g ∉ R b v1 ∧ g ∉ appN J R v2 ∧
      g ≠ e3 ∧ ¬ G.Adj g e3)
    (hL2 : L2 = [] ∨ ∃ g, L2 = [g] ∧ g ∈ appN J R v2 ∧ g ∉ R b v2 ∧ g ∉ appN J R v1 ∧
      g ≠ e3 ∧ ¬ G.Adj g e3)
    (hc : ∀ g ∈ L1, ∀ g' ∈ L2, g ≠ g' ∧ ¬ G.Adj g g')
    (hx1 : ∃ x ∈ R b v1 ++ L1, x ∈ X) (hx2 : ∃ x ∈ R b v2 ++ L2, x ∈ X) : False := by
  have P1 : ∀ g ∈ L1, g ∈ appN J R v1 ∧ g ∉ R b v1 ∧ g ∉ appN J R v2 ∧ g ≠ e3 ∧
      ¬ G.Adj g e3 := by
    rcases hL1 with h | ⟨g, h, hg⟩
    · simp [h]
    · intro x hx; rw [h, List.mem_singleton] at hx; rw [hx]; exact hg
  have P2 : ∀ g ∈ L2, g ∈ appN J R v2 ∧ g ∉ R b v2 ∧ g ∉ appN J R v1 ∧ g ≠ e3 ∧
      ¬ G.Adj g e3 := by
    rcases hL2 with h | ⟨g, h, hg⟩
    · simp [h]
    · intro x hx; rw [h, List.mem_singleton] at hx; rw [hx]; exact hg
  have ip1 : IsInducedPath G (R b v1 ++ L1) := by
    rcases hL1 with h | ⟨g, h, hg⟩
    · rw [h, List.append_nil]; exact rung_ip hR j1
    · rw [h]; exact ext_ip hR j1 hg.1 hg.2.1
  have ip2 : IsInducedPath G (R b v2 ++ L2) := by
    rcases hL2 with h | ⟨g, h, hg⟩
    · rw [h, List.append_nil]; exact rung_ip hR j2
    · rw [h]; exact ext_ip hR j2 hg.1 hg.2.1
  obtain ⟨t1, ht1⟩ := head_cons he1
  obtain ⟨t2, ht2⟩ := head_cons he2
  have q1 : e1 :: (t1 ++ L1) = R b v1 ++ L1 := by rw [ht1]; rfl
  have q2 : e2 :: (t2 ++ L2) = R b v2 ++ L2 := by rw [ht2]; rfl
  have A1 : ∀ x ∈ e1 :: (t1 ++ L1), x ∈ appVerts J R := by
    rw [q1]; intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact appVerts_of hR j1 hx
    · exact appN_app hR (P1 x hx).1
  have A2 : ∀ x ∈ e2 :: (t2 ++ L2), x ∈ appVerts J R := by
    rw [q2]; intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact appVerts_of hR j2 hx
    · exact appN_app hR (P2 x hx).1
  have A3 : ∀ x ∈ [e3], x ∈ appVerts J R := by
    intro x hx; rw [List.mem_singleton] at hx; rw [hx]
    exact appVerts_of hR j3 (mem_of_head he3)
  have T12 : SPGT.S61f.TrackPair G (e1 :: (t1 ++ L1)) (e2 :: (t2 ++ L2)) := by
    rw [q1, q2]
    exact tp_ext hR j1 j2 n12 (fun g hg => ⟨(P1 g hg).1, (P1 g hg).2.1, (P1 g hg).2.2.1⟩)
      (fun g hg => ⟨(P2 g hg).1, (P2 g hg).2.1, (P2 g hg).2.2.1⟩) hc
  have T13 : SPGT.S61f.TrackPair G (e1 :: (t1 ++ L1)) [e3] := by
    rw [q1]
    exact tp_e3 hR j1 j3 n13 he3 (fun g hg => ⟨(P1 g hg).2.1, (P1 g hg).2.2.2⟩)
  have T23 : SPGT.S61f.TrackPair G (e2 :: (t2 ++ L2)) [e3] := by
    rw [q2]
    exact tp_e3 hR j2 j3 n23 he3 (fun g hg => ⟨(P2 g hg).2.1, (P2 g hg).2.2.2⟩)
  have := SPGT.S58.lemma_6_1_c10 G (appVerts J R) X h9 e1 e2 e3 (t1 ++ L1) (t2 ++ L2) []
    (by rw [q1]; exact ip1) (by rw [q2]; exact ip2) (ip_single G e3) A1 A2 A3
    (by rw [q1]; exact hx1) (by rw [q2]; exact hx2) ⟨e3, by simp, e3X⟩ T12 T13 T23
  rcases this with h | h | h
  · exact e1X h.1
  · exact e1X h.1
  · exact e2X h.1
structure Cfg (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (X A B : Set V)
    (b v1 v2 v3 : W) (e1 e2 e3 f1 f2 : V) : Prop where
  app : IsAppearance J G R
  conn : IsThreeConn J
  satA : Saturates J (appS R) (appN J R) A
  satB : Saturates J (appS R) (appN J R) B
  XA : ∀ x, x ∈ X → x ∈ A
  XB : ∀ x, x ∈ X → x ∈ B
  ABX : ∀ x, x ∈ A → x ∈ B → x ∈ X
  h8 : ∀ x y, x ∈ appVerts J R → y ∈ appVerts J R → x ∈ A → x ∉ X → y ∈ B → y ∉ X →
    G.Adj x y
  h9 : SPGT.S61f.PenultProp G (appVerts J R) X
  j1 : J.Adj b v1
  j2 : J.Adj b v2
  j3 : J.Adj b v3
  n12 : v1 ≠ v2
  n13 : v1 ≠ v3
  n23 : v2 ≠ v3
  he1 : (R b v1).head? = some e1
  he2 : (R b v2).head? = some e2
  he3 : (R b v3).head? = some e3
  e1A : e1 ∈ A
  e1X : e1 ∉ X
  e2B : e2 ∈ B
  e2X : e2 ∉ X
  e3X : e3 ∈ X
  f1N : f1 ∈ appN J R v1
  f1X : f1 ∈ X
  f1e : f1 ≠ e3
  f1a : ¬ G.Adj f1 e3
  f2N : f2 ∈ appN J R v2
  f2X : f2 ∈ X
  f2e : f2 ≠ e3
  f2a : ¬ G.Adj f2 e3
  f1n : f1 ∉ appN J R v2
  f2n : f2 ∉ appN J R v1
variable {X A B : Set V} {b v1 v2 v3 : W} {e1 e2 e3 f1 f2 : V}
theorem Cfg.swap (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) :
    Cfg G J R X B A b v2 v1 v3 e2 e1 e3 f2 f1 where
  app := C.app
  conn := C.conn
  satA := C.satB
  satB := C.satA
  XA := C.XB
  XB := C.XA
  ABX := fun x h1 h2 => C.ABX x h2 h1
  h8 := fun x y hx hy h1 h2 h3 h4 => (C.h8 y x hy hx h3 h4 h1 h2).symm
  h9 := C.h9
  j1 := C.j2
  j2 := C.j1
  j3 := C.j3
  n12 := C.n12.symm
  n13 := C.n23
  n23 := C.n13
  he1 := C.he2
  he2 := C.he1
  he3 := C.he3
  e1A := C.e2B
  e1X := C.e2X
  e2B := C.e1A
  e2X := C.e1X
  e3X := C.e3X
  f1N := C.f2N
  f1X := C.f2X
  f1e := C.f2e
  f1a := C.f2a
  f2N := C.f1N
  f2X := C.f1X
  f2e := C.f1e
  f2a := C.f1a
  f1n := C.f2n
  f2n := C.f1n
theorem Cfg.s1 (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) :
    (∀ x ∈ R b v1, x ∉ X) ∧ (∀ x ∈ R b v2, x ∉ X) ∧ G.Adj f1 f2 := by
  have key := fun (L1 L2 : List V) hL1 hL2 hc hx1 hx2 =>
    c10app (L1 := L1) (L2 := L2) C.app C.h9 C.j1 C.j2 C.j3 C.n12 C.n13 C.n23 C.he1 C.he2 C.he3
      C.e1X C.e2X C.e3X hL1 hL2 hc hx1 hx2
  have r2 : (∃ g, [f2] = [g] ∧ g ∈ appN J R v2 ∧ g ∉ R b v2 ∧ g ∉ appN J R v1 ∧
      g ≠ e3 ∧ ¬ G.Adj g e3) ↔ f2 ∉ R b v2 := by
    constructor
    · rintro ⟨g, hg, h⟩; simp at hg; rw [hg]; exact h.2.1
    · intro h; exact ⟨f2, rfl, C.f2N, h, C.f2n, C.f2e, C.f2a⟩
  have r1 : (∃ g, [f1] = [g] ∧ g ∈ appN J R v1 ∧ g ∉ R b v1 ∧ g ∉ appN J R v2 ∧
      g ≠ e3 ∧ ¬ G.Adj g e3) ↔ f1 ∉ R b v1 := by
    constructor
    · rintro ⟨g, hg, h⟩; simp at hg; rw [hg]; exact h.2.1
    · intro h; exact ⟨f1, rfl, C.f1N, h, C.f1n, C.f1e, C.f1a⟩
  have hB1 : ∀ x ∈ R b v1, x ∉ X := by
    intro x hx hxX
    by_cases hB2 : ∃ y ∈ R b v2, y ∈ X
    · obtain ⟨y, hy, hyX⟩ := hB2
      exact key [] [] (Or.inl rfl) (Or.inl rfl) (by simp)
        ⟨x, by simpa using hx, hxX⟩ ⟨y, by simpa using hy, hyX⟩
    · have f2B : f2 ∉ R b v2 := fun h => hB2 ⟨f2, h, C.f2X⟩
      exact key [] [f2] (Or.inl rfl) (Or.inr (r2.2 f2B)) (by simp)
        ⟨x, by simpa using hx, hxX⟩ ⟨f2, by simp, C.f2X⟩
  have hB2 : ∀ x ∈ R b v2, x ∉ X := by
    intro x hx hxX
    have f1B : f1 ∉ R b v1 := fun h => hB1 f1 h C.f1X
    exact key [f1] [] (Or.inr (r1.2 f1B)) (Or.inl rfl) (by simp)
      ⟨f1, by simp, C.f1X⟩ ⟨x, by simpa using hx, hxX⟩
  refine ⟨hB1, hB2, ?_⟩
  by_contra hna
  have f1B : f1 ∉ R b v1 := fun h => hB1 f1 h C.f1X
  have f2B : f2 ∉ R b v2 := fun h => hB2 f2 h C.f2X
  have hne : f1 ≠ f2 := by
    intro h; apply C.f2n; rw [← h]; exact C.f1N
  exact key [f1] [f2] (Or.inr (r1.2 f1B)) (Or.inr (r2.2 f2B))
    (by intro g hg g' hg'; simp at hg hg'; rw [hg, hg']; exact ⟨hne, hna⟩)
    ⟨f1, by simp, C.f1X⟩ ⟨f2, by simp, C.f2X⟩
theorem head_ex {l : List V} (h : l ≠ []) : ∃ z, l.head? = some z := by
  rcases l with _ | ⟨a, t⟩
  · exact absurd rfl h
  · exact ⟨a, rfl⟩
theorem Cfg.nob (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) {z : V}
    (h1 : z ∈ appN J R v1) (h2 : z ∈ appN J R v2) : False := by
  have hR := C.app
  obtain ⟨-, -, a12⟩ := C.s1
  have n1 : z ≠ f1 := by intro h; rw [h] at h2; exact C.f1n h2
  have n2 : z ≠ f2 := by intro h; rw [h] at h1; exact C.f2n h1
  obtain ⟨t, t1, t2, t3⟩ := tri hR (appN_app hR h1) (appN_app hR C.f1N) (appN_app hR C.f2N)
    (adjN hR h1 C.f1N n1) (adjN hR h2 C.f2N n2) a12
  by_cases ht1 : t = v1
  · rw [ht1] at t3; exact C.f2n t3
  by_cases ht2 : t = v2
  · rw [ht2] at t2; exact C.f1n t2
  obtain ⟨j12, r12⟩ := two_N hR C.n12 h1 h2
  rcases appN_end hR j12 (by rw [r12]; simp) t1 with h | h
  · exact ht1 h
  · exact ht2 h
theorem Cfg.s2 (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) :
    ∀ x ∈ appN J R v1, x ∈ X → x = f1 := by
  obtain ⟨hB1, hB2, a12⟩ := C.s1
  have hR := C.app
  intro x hxN hxX
  by_contra hxf
  have xB : x ∉ R b v1 := fun h => hB1 x h hxX
  have f2B : f2 ∉ R b v2 := fun h => hB2 f2 h C.f2X
  have f1B : f1 ∉ R b v1 := fun h => hB1 f1 h C.f1X
  have xf2 : x ≠ f2 := by intro h; apply C.f2n; rw [← h]; exact hxN
  have nxf2 : ¬ G.Adj x f2 := by
    intro hadj
    have a1 : G.Adj f1 x := adjN hR C.f1N hxN (Ne.symm hxf)
    obtain ⟨t, h1, h2, h3⟩ := tri hR (appN_app hR C.f1N) (appN_app hR hxN)
      (appN_app hR C.f2N) a1 a12 hadj
    by_cases ht : t = v1
    · rw [ht] at h3; exact C.f2n h3
    · exact hxf (inter_eq hR (Ne.symm ht) hxN h2 C.f1N h1)
  have xn2 : x ∉ appN J R v2 := fun h => nxf2 (adjN hR h C.f2N xf2)
  obtain ⟨w, hvw, hh⟩ := hxN
  have hwb : w ≠ b := by
    intro h; rw [h] at hh; exact xB ((mem_rev hR C.j1).1 (mem_of_head hh))
  have xe3 : x ≠ e3 := by
    intro h
    have : s(v1, w) = s(b, v3) :=
      same_edge hR hvw C.j3 (mem_of_head hh) (h ▸ mem_of_head C.he3)
    rcases sym2_cases this with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact C.j1.ne h1.symm
    · exact C.n13 h1
  by_cases hm : G.Adj x e3
  · have hs : s(v1, w) ≠ s(b, v3) := sne (Or.inl C.j1.ne.symm) (Or.inl C.n13)
    obtain ⟨t, ht1, ht2, hxt, he3t⟩ :=
      adj_cross hR hvw C.j3 hs (mem_of_head hh) (mem_of_head C.he3) hm
    have htw : t = w ∧ w = v3 := by
      rcases ht1 with h | h
      · rcases ht2 with h' | h'
        · exact absurd (h'.symm.trans h) C.j1.ne
        · exact absurd (h.symm.trans h') C.n13
      · rcases ht2 with h' | h'
        · exact absurd (h.symm.trans h') hwb
        · exact ⟨h, h.symm.trans h'⟩
    obtain ⟨htw, hw3⟩ := htw
    rw [htw, hw3] at hxt he3t
    rw [hw3] at hh hvw
    have r13 : R v1 v3 = [x] := single_of_N hR hvw hh hxt
    have rb3 : R b v3 = [e3] := single_of_N hR C.j3 C.he3 he3t
    have hev : Even (R b v1).length :=
      par_diag hR C.j3 hvw.symm C.j1 (by rw [rb3]; rfl) (by rw [rev hR hvw, r13]; rfl)
    have hl1 : 1 ≤ (R b v1).length := List.length_pos_iff.2 (rung_ne hR C.j1)
    have hl2 : 2 ≤ (R b v1).length := by obtain ⟨k, hk⟩ := hev; omega
    have e3m : e3 ∉ R b v1 ++ [f1] := by
      intro h
      rcases List.mem_append.1 h with h | h
      · exact ne_of_rungs hR C.j3 C.j1 (sne (Or.inr C.n13.symm) (Or.inl C.j1.ne))
          (mem_of_head C.he3) h rfl
      · simp at h; exact C.f1e h.symm
    have hP : IsInducedPath G (e3 :: (R b v1 ++ [f1])) := by
      refine ip_cons (ext_ip hR C.j1 C.f1N f1B) e3m ?_
      · intro y hy
        rw [head_app (rung_ne hR C.j1)]
        rcases List.mem_append.1 hy with hy | hy
        · rw [hR.2.2.2.1 b v3 v1 C.j3 C.j1 C.n13.symm e3 (mem_of_head C.he3) y hy]
          simp [C.he3]
        · simp at hy; rw [hy]
          constructor
          · intro h; exact absurd h.symm C.f1a
          · intro h; exact absurd (mem_of_head h) f1B
    obtain ⟨t1, ht1⟩ := head_cons C.he1
    obtain ⟨l1, r1, hr1⟩ : ∃ l1 r1, (R b v1).reverse = l1 :: r1 := by
      rcases hq : (R b v1).reverse with _ | ⟨a, r⟩
      · exact absurd (List.reverse_eq_nil_iff.1 hq) (rung_ne hR C.j1)
      · exact ⟨a, r, rfl⟩
    have l1m : l1 ∈ R b v1 := by
      rw [← List.mem_reverse, hr1]; simp
    have hlen : (e3 :: (R b v1 ++ [f1])).length = (R b v1).length + 2 := by simp
    have key := C.h9 (e3 :: (R b v1 ++ [f1])) hP ?_ (by omega) ?_ ?_ ?_ ?_ f2
      (appN_app hR C.f2N) C.f2X
    · rcases key with k | k
      · have := k e1 (by rw [ht1]; simp)
        obtain ⟨n1, n2⟩ := rung_vs_f hR C.j1 C.j2 (mem_of_head C.he1) C.f2N f2B C.f2n
        rcases this with h | h
        · exact n1 h.symm
        · exact n2 h.symm
      · have := k l1 (by simp [List.reverse_append, hr1])
        obtain ⟨n1, n2⟩ := rung_vs_f hR C.j1 C.j2 l1m C.f2N f2B C.f2n
        rcases this with h | h
        · exact n1 h.symm
        · exact n2 h.symm
    · intro y hy
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h
      · rw [h]; exact appVerts_of hR C.j3 (mem_of_head C.he3)
      · exact appVerts_of hR C.j1 h
      · rw [h]; exact appN_app hR C.f1N
    · rw [hlen]; obtain ⟨k, hk⟩ := hev; exact ⟨k + 1, by omega⟩
    · intro y hy; simp at hy; subst hy; exact C.e3X
    · intro y hy; rw [← List.cons_append, List.getLast?_concat] at hy; simp at hy; subst hy; exact C.f1X
    · intro y hy
      simp only [List.tail_cons, List.dropLast_concat] at hy
      exact hB1 y hy
  · exact c10app (L1 := [x]) (L2 := [f2]) hR C.h9 C.j1 C.j2 C.j3 C.n12 C.n13 C.n23 C.he1
      C.he2 C.he3 C.e1X C.e2X C.e3X (Or.inr ⟨x, rfl, ⟨w, hvw, hh⟩, xB, xn2, xe3, hm⟩)
      (Or.inr ⟨f2, rfl, C.f2N, f2B, C.f2n, C.f2e, C.f2a⟩)
      (by intro g hg g' hg'; simp at hg hg'; rw [hg, hg']; exact ⟨xf2, nxf2⟩)
      ⟨x, by simp, hxX⟩ ⟨f2, by simp, C.f2X⟩
theorem Cfg.s3 (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) :
    R b v1 = [e1] ∧ ∃ x1 d1, J.Adj v1 x1 ∧ x1 ≠ b ∧ (R v1 x1).head? = some d1 ∧ d1 ∈ B ∧
      d1 ∉ X ∧ d1 ∉ A ∧ ∀ y, J.Adj v1 y → y = b ∨ y = x1 ∨ (R v1 y).head? = some f1 := by
  have hR := C.app
  obtain ⟨hB1, hB2, a12⟩ := C.s1
  have u1 := C.s2
  obtain ⟨w1, hw1, hf1⟩ := C.f1N
  have hw1b : w1 ≠ b := by
    intro h; rw [h] at hf1; exact hB1 f1 ((mem_rev hR C.j1).1 (mem_of_head hf1)) C.f1X
  have hdist : ∀ y y' z, J.Adj v1 y → J.Adj v1 y' → (R v1 y).head? = some z →
      (R v1 y').head? = some z → y = y' := by
    intro y y' z hy hy' h1 h2
    by_contra hne
    exact ne_of_rungs hR hy hy' (sne (Or.inr hne) (Or.inl hy'.ne)) (mem_of_head h1)
      (mem_of_head h2) rfl
  have hnX : ∀ y z, J.Adj v1 y → (R v1 y).head? = some z → y ≠ w1 → z ∉ X := by
    intro y z hy hz hyw hzX
    have := u1 z ⟨y, hy, hz⟩ hzX
    rw [this] at hz; exact hyw (hdist y w1 f1 hy hw1 hz hf1)
  obtain ⟨x, hx, hxb, hxw⟩ := three_nbrs C.conn v1 b w1 C.j1.ne hw1.ne.symm
  obtain ⟨h, hh⟩ := head_ex (rung_ne hR hx)
  have hX : h ∉ X := hnX x h hx hh hxw
  obtain ⟨l1, hl1⟩ := head_ex (rung_ne hR C.j1.symm)
  have l1X : l1 ∉ X := hB1 l1 ((mem_rev hR C.j1).1 (mem_of_head hl1))
  have sA : l1 ∈ A ∨ h ∈ A := by
    by_contra hc; push Not at hc
    exact hxb (sat_use hR C.satA C.j1.symm hx hl1 hh hc.1 hc.2).symm
  have sB : l1 ∈ B ∨ h ∈ B := by
    by_contra hc; push Not at hc
    exact hxb (sat_use hR C.satB C.j1.symm hx hl1 hh hc.1 hc.2).symm
  have hav : h ∈ appVerts J R := appVerts_of hR hx (mem_of_head hh)
  have hsing : R b v1 = [e1] := by
    rcases sA with lA | hA
    · rcases sB with lB | hB
      · exact absurd (C.ABX l1 lA lB) l1X
      · have hadj := C.h8 e1 h (appVerts_of hR C.j1 (mem_of_head C.he1)) hav C.e1A C.e1X hB hX
        obtain ⟨t, ht1, ht2, he1t, -⟩ := adj_cross hR C.j1 hx
          (sne (Or.inl C.j1.ne) (Or.inl hxb.symm)) (mem_of_head C.he1) (mem_of_head hh) hadj
        have htv : t = v1 := by
          rcases ht1 with e | e
          · rcases ht2 with e' | e'
            · exact absurd (e.symm.trans e') C.j1.ne
            · exact absurd (e'.symm.trans e) hxb
          · exact e
        rw [htv] at he1t
        exact single_of_N hR C.j1 C.he1 he1t
    · rcases sB with lB | hB
      · exfalso
        have hadj := C.h8 h e2 hav (appVerts_of hR C.j2 (mem_of_head C.he2)) hA hX C.e2B C.e2X
        obtain ⟨t, ht1, ht2, hht, -⟩ := adj_cross hR hx C.j2
          (sne (Or.inl C.j1.ne.symm) (Or.inl C.n12)) (mem_of_head hh) (mem_of_head C.he2) hadj
        rcases ht1 with e | e
        · rcases ht2 with e' | e'
          · exact C.j1.ne (e'.symm.trans e)
          · exact C.n12 (e.symm.trans e')
        · rcases ht2 with e' | e'
          · exact hxb (e.symm.trans e')
          · rw [e'] at hht; exact C.nob (headN hR hx hh) hht
      · exact absurd (C.ABX h hA hB) hX
  have hl1e : l1 = e1 := by
    rw [rev hR C.j1, hsing] at hl1; simp at hl1; exact hl1.symm
  rw [hl1e] at hl1
  have e1B : e1 ∉ B := fun hb => C.e1X (C.ABX e1 C.e1A hb)
  have hB : h ∈ B := by
    rcases sB with lB | hB
    · rw [hl1e] at lB; exact absurd lB e1B
    · exact hB
  have hA : h ∉ A := fun ha => hX (C.ABX h ha hB)
  refine ⟨hsing, x, h, hx, hxb, hh, hB, hX, hA, ?_⟩
  intro y hy
  by_cases hyb : y = b
  · exact Or.inl hyb
  by_cases hyx : y = x
  · exact Or.inr (Or.inl hyx)
  by_cases hyw : y = w1
  · rw [hyw]; exact Or.inr (Or.inr hf1)
  exfalso
  obtain ⟨z, hz⟩ := head_ex (rung_ne hR hy)
  have zX : z ∉ X := hnX y z hy hz hyw
  by_cases zA : z ∈ A
  · have zB : z ∉ B := fun hb => zX (C.ABX z zA hb)
    exact hyb (sat_use hR C.satB C.j1.symm hy hl1 hz e1B zB).symm
  · exact hyx (sat_use hR C.satA hy hx hz hh zA hA)
theorem two_of_adj {l : List V} (hl : IsInducedPath G l) {x y : V} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (hxy : G.Adj x y) : l = [x, y] := by
  have hx' := hx; have hy' := hy
  rw [List.head?_eq_getElem?] at hx'
  rw [List.getLast?_eq_getElem?] at hy'
  have h := (ip_adj hl hx' hy').1 hxy
  have hlen := lt_of_get hy'
  have hl2 : l.length = 2 := by
    rcases h with h | h
    · omega
    · have : l.length - 1 = 0 := by omega
      rw [this] at hy'; rw [hx'] at hy'
      exact absurd (Option.some_inj.1 hy') hxy.ne
  rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
  · simp at hl2
  · simp at hl2
  · simp at hx hy; rw [hx, hy]
  · simp at hl2
theorem meet2 (hR : IsAppearance J G R) {v1 v2 a c : W} (n12 : v1 ≠ v2) (ha : J.Adj v1 a)
    (hc : J.Adj v2 c) {x y : V} (hx : (R v1 a).head? = some x) (hy : (R v2 c).head? = some y)
    (hadj : G.Adj x y) (hxn : x ∉ appN J R v2) (hyn : y ∉ appN J R v1) :
    (a = v2 ∧ c = v1 ∧ R v1 v2 = [x, y]) ∨ (a = c ∧ R v1 a = [x] ∧ R v2 a = [y]) := by
  by_cases hs : s(v1, a) = s(v2, c)
  · rcases sym2_cases hs with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1 n12
    · left
      rw [← h1] at hc hy; rw [h2] at ha hx
      refine ⟨h2, h1.symm, ?_⟩
      rw [rev hR ha, List.head?_reverse] at hy
      exact two_of_adj (rung_ip hR ha) hx hy hadj
  · obtain ⟨t, ht1, ht2, hxt, hyt⟩ := adj_cross hR ha hc hs (mem_of_head hx) (mem_of_head hy) hadj
    rcases ht1 with e | e
    · rw [e] at hyt; exact absurd hyt hyn
    · rcases ht2 with e' | e'
      · rw [e'] at hxt; exact absurd hxt hxn
      · right
        have hac : a = c := e.symm.trans e'
        refine ⟨hac, single_of_N hR ha hx (e ▸ hxt), ?_⟩
        rw [hac]; exact single_of_N hR hc hy (e' ▸ hyt)
theorem nadj_at (hR : IsAppearance J G R) {u a c : W} (ha : J.Adj u a) (hc : J.Adj u c)
    (hac : a ≠ c) {y z : V} (hy : y ∈ R u a) (hz : z ∈ R u c)
    (hn : (R u a).head? ≠ some y ∨ (R u c).head? ≠ some z) : ¬ G.Adj y z := by
  rw [hR.2.2.2.1 u a c ha hc hac y hy z hz]
  rintro ⟨h1, h2⟩
  rcases hn with h | h
  · exact h h1
  · exact h h2
theorem ip4 {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nbd : ¬ G.Adj b d) (d1 : a ≠ c) (d2 : a ≠ d)
    (d3 : b ≠ d) : IsInducedPath G [a, b, c, d] := by
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  refine ⟨by simp, ?_, ?_⟩
  · simp [hab.ne, hbc.ne, hcd.ne, d1, d2, d3]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm, nac, nad, nbd, nca, nda, ndb]
theorem pen4 {X : Set V} (h9 : SPGT.S61f.PenultProp G (appVerts J R) X) {a b c d f : V}
    (hp : IsInducedPath G [a, b, c, d]) (ha : a ∈ appVerts J R) (hb : b ∈ appVerts J R)
    (hc : c ∈ appVerts J R) (hd : d ∈ appVerts J R) (aX : a ∈ X) (bX : b ∉ X) (cX : c ∉ X)
    (dX : d ∈ X) (hf : f ∈ appVerts J R) (fX : f ∈ X) :
    ((f = a ∨ G.Adj f a) ∧ (f = b ∨ G.Adj f b)) ∨ ((f = d ∨ G.Adj f d) ∧ (f = c ∨ G.Adj f c)) := by
  have := h9 [a, b, c, d] hp (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by simp) ⟨2, rfl⟩
    (by intro x hx; simp at hx; subst hx; exact aX) (by intro x hx; simp at hx; subst hx; exact dX)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) f hf fX
  rcases this with h | h
  · left; exact ⟨h a (by simp), h b (by simp)⟩
  · right; exact ⟨h d (by simp), h c (by simp)⟩
theorem tri1 (hR : IsAppearance J G R) {a b c : W} {x y z : V} (hab : J.Adj a b) (hbc : J.Adj b c)
    (hac : J.Adj a c) (h1 : R a b = [x]) (h2 : R b c = [y]) (h3 : R a c = [z]) : False := by
  have := par_diag hR hab hbc hac (by rw [h1]; rfl) (by rw [h2]; rfl)
  rw [h3] at this
  simp at this
theorem k4_from4 {w₁ w₂ w₃ w₄ : W} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hall : ∀ u, u = w₁ ∨ u = w₂ ∨ u = w₃ ∨ u = w₄)
    (a12 : J.Adj w₁ w₂) (a13 : J.Adj w₁ w₃) (a14 : J.Adj w₁ w₄) (a23 : J.Adj w₂ w₃)
    (a24 : J.Adj w₂ w₄) (a34 : J.Adj w₃ w₄) : IsK4Graph J := by
  refine k4_of ?_ (card4 h12 h13 h14 h23 h24 h34 hall)
  intro a c
  constructor
  · exact fun h => h.ne
  · intro hne
    rcases hall a with rfl | rfl | rfl | rfl <;> rcases hall c with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | assumption | exact SimpleGraph.Adj.symm ‹_›
theorem odd_par4 (hR : IsAppearance J G R) {u a b c : W} (hua : J.Adj u a) (hab : J.Adj a b)
    (hbc : J.Adj b c) (huc : J.Adj u c) (h1 : (R u a).length = 1) (h2 : (R a b).length = 1)
    (h3 : (R b c).length = 1) : Odd (R u c).length := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have e1 := hcol _ _ hua
  have e2 := hcol _ _ hab
  have e3 := hcol _ _ hbc
  have e4 := hcol _ _ huc
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  have : ((R u c).length : ZMod 2) = 1 := by
    rw [← e4]
    push_cast at e1 e2 e3
    revert e1 e2 e3
    generalize col u = p; generalize col a = q; generalize col b = r; generalize col c = s
    revert p q r s; decide
  exact (ZMod.natCast_eq_one_iff_odd).1 this
theorem Cfg.f1meet (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) {v : W} (jv : J.Adj v1 v)
    {d : V} (rv : R v1 v = [d]) (dX : d ∉ X) {w : W} (hw : J.Adj v1 w)
    (hf : (R v1 w).head? = some f1) : w ≠ v := by
  intro h; rw [h, rv] at hf; simp at hf; rw [hf] at dX; exact dX C.f1X
theorem Cfg.s5 (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) (hs1 : R b v1 = [e1])
    (hs2 : R b v2 = [e2]) {v : W} (jv1 : J.Adj v1 v) (jv2 : J.Adj v2 v) (hvb : v ≠ b)
    {d1 d2 : V} (r1 : R v1 v = [d1]) (r2 : R v2 v = [d2]) (d1X : d1 ∉ X) (d1A : d1 ∉ A)
    (d2A : d2 ∈ A) (d2X : d2 ∉ X) (d2B : d2 ∉ B) {y : W} {g : V} (hy : J.Adj v y)
    (hy1 : y ≠ v1) (hy2 : y ≠ v2) (hg : (R v y).head? = some g) :
    g ∈ X ∧ ((y = b ∧ v = v3 ∧ R b v3 = [e3, g]) ∨
      (y = v3 ∧ v ≠ v3 ∧ R v v3 = [g] ∧ R b v3 = [e3])) := by
  have hR := C.app
  have hd1 : (R v v1).head? = some d1 := by rw [rev hR jv1, r1]; rfl
  have hd2 : (R v v2).head? = some d2 := by rw [rev hR jv2, r2]; rfl
  have gA : g ∈ A := by
    by_contra gA
    exact hy1 (sat_use (u := v) (v := v1) (w := y) hR C.satA jv1.symm hy hd1 hg d1A gA).symm
  have gB : g ∈ B := by
    by_contra gB
    exact hy2 (sat_use (u := v) (v := v2) (w := y) hR C.satB jv2.symm hy hd2 hg d2B gB).symm
  have gX : g ∈ X := C.ABX g gA gB
  refine ⟨gX, ?_⟩
  have gN : g ∈ appN J R v := headN hR hy hg
  have e3N : e3 ∈ appN J R b := headN hR C.j3 C.he3
  have v1b : v1 ≠ b := C.j1.ne.symm
  have tri3 : v = v3 → R b v3 = [e3] → False := by
    intro hv h3; rw [hv] at r1 jv1
    exact tri1 hR C.j1 jv1 C.j3 hs1 r1 h3
  by_cases hm : g = e3 ∨ G.Adj g e3
  · rcases hm with hm | hm
    · exfalso
      have : s(v, y) = s(b, v3) := same_edge hR hy C.j3 (mem_of_head hg) (hm ▸ mem_of_head C.he3)
      rcases sym2_cases this with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hvb h1
      · rw [h2] at hg hy; rw [h1] at hg hy
        rw [rev hR hy.symm, List.head?_reverse, hm] at hg
        exact tri3 h1 (single_of_head_last (rung_ip hR C.j3).2.1 C.he3 hg)
    · by_cases hs : s(v, y) = s(b, v3)
      · rcases sym2_cases hs with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact absurd h1 hvb
        · left
          refine ⟨h2, h1, ?_⟩
          rw [h2, h1] at hg hy
          rw [rev hR hy.symm, List.head?_reverse] at hg
          exact two_of_adj (rung_ip hR C.j3) C.he3 hg hm.symm
      · obtain ⟨t, ht1, ht2, hgt, het⟩ :=
          adj_cross hR hy C.j3 hs (mem_of_head hg) (mem_of_head C.he3) hm
        rcases ht1 with e | e
        · rcases ht2 with e' | e'
          · exact absurd (e.symm.trans e') hvb
          · exact absurd (single_of_N hR C.j3 C.he3 (e' ▸ het)) (tri3 (e.symm.trans e'))
        · rcases ht2 with e' | e'
          · exfalso
            have hyb : y = b := e.symm.trans e'
            rw [hyb] at hy hg
            have rvb : R v b = [g] := single_of_N hR hy hg (e' ▸ hgt)
            have : R b v = [g] := by rw [rev hR hy, rvb]; rfl
            exact tri1 hR C.j1 jv1 hy.symm hs1 r1 this
          · right
            have hy3 : y = v3 := e.symm.trans e'
            rw [hy3] at hy hg
            exact ⟨hy3, hy.ne, single_of_N hR hy hg (e' ▸ hgt),
              single_of_N hR C.j3 C.he3 (e' ▸ het)⟩
  · exfalso
    push Not at hm
    obtain ⟨hne3, hna3⟩ := hm
    have e2N : e2 ∈ appN J R v2 := lastN hR C.j2 (by rw [hs2]; rfl)
    have d2N : d2 ∈ appN J R v2 := headN hR jv2 (by rw [r2]; rfl)
    have d2Nv : d2 ∈ appN J R v := headN hR jv2.symm hd2
    have gd2 : g ≠ d2 := by intro h; rw [h] at gX; exact d2X gX
    have d2e2 : d2 ≠ e2 := by
      intro h; rw [h] at d2A; exact C.e2X (C.ABX e2 d2A C.e2B)
    have e2e3 : e2 ≠ e3 := by intro h; apply C.e2X; rw [h]; exact C.e3X
    have ge2 : g ≠ e2 := by intro h; rw [h] at gX; exact C.e2X gX
    have d2e3 : d2 ≠ e3 := by intro h; rw [h] at d2X; exact d2X C.e3X
    have a1 : G.Adj g d2 := adjN hR gN d2Nv gd2
    have a2 : G.Adj d2 e2 := adjN hR d2N e2N d2e2
    have a3 : G.Adj e2 e3 := adjN hR (headN hR C.j2 C.he2) e3N e2e3
    have n1 : ¬ G.Adj g e2 := by
      intro hadj
      obtain ⟨t, ht1, ht2, hgt, -⟩ := adj_cross hR hy C.j2 (sne (Or.inl hvb) (Or.inl jv2.ne.symm))
        (mem_of_head hg) (mem_of_head C.he2) hadj
      rcases ht1 with e | e
      · rcases ht2 with e' | e'
        · exact hvb (e.symm.trans e')
        · exact jv2.ne (e'.symm.trans e)
      · rcases ht2 with e' | e'
        · rw [e'] at hgt; exact hna3 (adjN hR hgt e3N hne3)
        · exact hy2 (e.symm.trans e')
    have n3 : ¬ G.Adj d2 e3 := by
      intro hadj
      obtain ⟨t, ht1, ht2, -, het⟩ := adj_cross hR jv2 C.j3
        (sne (Or.inl C.j2.ne.symm) (Or.inl C.n23)) (by rw [r2]; simp) (mem_of_head C.he3) hadj
      rcases ht1 with e | e
      · rcases ht2 with e' | e'
        · exact C.j2.ne (e'.symm.trans e)
        · exact C.n23 (e.symm.trans e')
      · rcases ht2 with e' | e'
        · exact hvb (e.symm.trans e')
        · exact tri3 (e.symm.trans e') (single_of_N hR C.j3 C.he3 (e' ▸ het))
    have hp := ip4 a1 a2 a3 n1 hna3 n3 ge2 hne3 d2e3
    have := pen4 C.h9 hp (appN_app hR gN) (appN_app hR d2N) (appN_app hR e2N) (appN_app hR e3N)
      gX d2X C.e2X C.e3X (appN_app hR C.f1N) C.f1X
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · obtain ⟨w1, hw1, hf1⟩ := C.f1N
      have f1d2 : f1 ≠ d2 := by intro h; apply d2X; rw [← h]; exact C.f1X
      rcases h with h | hadj
      · exact f1d2 h
      · obtain ⟨t, ht1, ht2, hft, -⟩ := adj_cross hR hw1 jv2 (sne (Or.inl C.n12) (Or.inl jv1.ne))
          (mem_of_head hf1) (by rw [r2]; simp) hadj
        rcases ht1 with e | e
        · rcases ht2 with e' | e'
          · exact C.n12 (e.symm.trans e')
          · exact jv1.ne (e.symm.trans e')
        · rcases ht2 with e' | e'
          · rw [e'] at hft; exact C.f1n hft
          · exact C.f1meet jv1 r1 d1X hw1 hf1 (e.symm.trans e')
    · rcases h with h | h
      · exact C.f1e h
      · exact C.f1a h
def Out (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (X A B : Set V)
    (e1 e2 e3 f1 f2 : V) : Prop :=
  ((IsK33Graph J ∨ IsK4Graph J) ∧
      ∃ c₁ c₂, J.Adj c₁ c₂ ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length) ∨
  (IsK4Graph J ∧ IsDegenerateApp J R ∧ ∃ d₂ d₁ g : V,
     (∀ x ∈ [e1, d₂], x ∈ appVerts J R ∧ x ∈ A ∧ x ∉ X) ∧
     (∀ x ∈ [e2, d₁], x ∈ appVerts J R ∧ x ∈ B ∧ x ∉ X) ∧
     (∀ x ∈ [f1, f2, e3], x ∈ appVerts J R ∧ x ∈ X) ∧
     (e1 ≠ d₂ ∧ e2 ≠ d₁ ∧ f1 ≠ e3 ∧ f2 ≠ e3) ∧
     (G.Adj e1 d₁ ∧ G.Adj e1 e2 ∧ G.Adj e1 f1 ∧ G.Adj e1 e3 ∧ G.Adj f2 d₂ ∧ G.Adj f2 e2 ∧
          G.Adj f2 f1 ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e2 ∧ G.Adj d₁ f1 ∧ G.Adj e2 e3) ∧
     (¬ G.Adj e1 d₂ ∧ ¬ G.Adj e1 f2 ∧ ¬ G.Adj d₂ f1 ∧ ¬ G.Adj d₂ e3 ∧ ¬ G.Adj e2 d₁ ∧
          ¬ G.Adj e2 f1 ∧ ¬ G.Adj d₁ f2 ∧ ¬ G.Adj d₁ e3 ∧ ¬ G.Adj f1 e3 ∧ ¬ G.Adj f2 e3) ∧
     (∀ x ∈ [e1, d₂, e2, d₁], g ≠ x ∧ ¬ G.Adj g x)) ∨
  (IsK33Graph J ∧ IsDegenerateApp J R ∧ ∃ ε : Fin 3 → Fin 3 → V,
     (∀ i j k l, ε i j = ε k l → i = k ∧ j = l) ∧
     (∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l)) ∧
     (∀ x ∈ [ε 0 0, ε 1 1], x ∈ appVerts J R ∧ x ∈ A ∧ x ∉ X) ∧
     (∀ x ∈ [ε 0 1, ε 1 0], x ∈ appVerts J R ∧ x ∈ B ∧ x ∉ X) ∧
     (∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∈ appVerts J R ∧ x ∈ X)) ∨
  (IsK4Graph J ∧ (appVerts J R).ncard = 8)
theorem hd_uniq (hR : IsAppearance J G R) {a y y' : W} (hy : J.Adj a y) (hy' : J.Adj a y') {z : V}
    (h1 : (R a y).head? = some z) (h2 : (R a y').head? = some z) : y = y' := by
  by_contra hne
  exact ne_of_rungs hR hy hy' (sne (Or.inr hne) (Or.inl hy'.ne)) (mem_of_head h1)
    (mem_of_head h2) rfl
theorem ne_AB {X A B : Set V} (ABX : ∀ x, x ∈ A → x ∈ B → x ∈ X) {x y : V} (hx : x ∈ A)
    (hy : y ∈ B) (hyX : y ∉ X) (hxX : x ∉ X) : x ≠ y := by
  intro h; rw [h] at hx; exact hyX (ABX y hx hy)
theorem ne_X {X : Set V} {x y : V} (hx : x ∈ X) (hy : y ∉ X) : x ≠ y := by
  intro h; rw [h] at hx; exact hy hx
theorem Cfg.caseS (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) (hs1 : R b v1 = [e1])
    (hs2 : R b v2 = [e2]) (j12 : J.Adj v1 v2) {d1 d2 : V} (r12 : R v1 v2 = [d1, d2])
    (d1B : d1 ∈ B) (d1X : d1 ∉ X) (d2A : d2 ∈ A) (d2X : d2 ∉ X)
    (N1 : ∀ y, J.Adj v1 y → y = b ∨ y = v2 ∨ (R v1 y).head? = some f1)
    (N2 : ∀ y, J.Adj v2 y → y = b ∨ y = v1 ∨ (R v2 y).head? = some f2) :
    Out G J R X A B e1 e2 e3 f1 f2 := by
  have hR := C.app
  obtain ⟨hB1, hB2, a12⟩ := C.s1
  obtain ⟨w1, hw1, hf1⟩ := C.f1N
  obtain ⟨w2, hw2, hf2⟩ := C.f2N
  have hw1b : w1 ≠ b := by
    intro h; rw [h] at hf1; exact hB1 f1 ((mem_rev hR C.j1).1 (mem_of_head hf1)) C.f1X
  have hw1v2 : w1 ≠ v2 := by
    intro h; rw [h, r12] at hf1; simp at hf1; rw [hf1] at d1X; exact d1X C.f1X
  rcases meet2 hR C.n12 hw1 hw2 hf1 hf2 a12 C.f1n C.f2n with h | ⟨hw12, r1u, r2u⟩
  · exact absurd h.1 hw1v2
  subst hw12
  have hv1b : v1 ≠ b := C.j1.ne.symm
  have hv2b : v2 ≠ b := C.j2.ne.symm
  have hv3b : v3 ≠ b := C.j3.ne.symm
  have hcl := all_in_closed C.conn (S := {b, w1}) Finset.card_le_two
    (C := {x | x = v1 ∨ x = v2}) (b := v1) (Or.inl rfl) (by simp [hv1b, hw1.ne]) (by
      intro x hx hxS y hxy hyS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
      rcases hx with rfl | rfl
      · rcases N1 y hxy with h | h | h
        · exact absurd h hyS.1
        · exact Or.inr h
        · exact absurd (hd_uniq hR hxy hw1 h hf1) hyS.2
      · rcases N2 y hxy with h | h | h
        · exact absurd h hyS.1
        · exact Or.inl h
        · exact absurd (hd_uniq hR hxy hw2 h hf2) hyS.2)
  have hu3 : w1 = v3 := by
    by_contra hne
    rcases hcl v3 (by simp [hv3b, Ne.symm hne]) with h | h
    · exact C.n13 h.symm
    · exact C.n23 h.symm
  subst hu3
  have hall : ∀ w, w = b ∨ w = v1 ∨ w = v2 ∨ w = w1 := by
    intro w
    by_cases h1 : w = b
    · exact Or.inl h1
    by_cases h2 : w = w1
    · exact Or.inr (Or.inr (Or.inr h2))
    rcases hcl w (by simp [h1, h2]) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hK : IsK4Graph J := k4_from4 (Ne.symm hv1b) (Ne.symm hv2b) (Ne.symm hv3b) C.n12 C.n13 C.n23
    hall C.j1 C.j2 C.j3 j12 hw1 hw2
  have e1b : e1 ∈ appN J R b := headN hR C.j1 C.he1
  have e2b : e2 ∈ appN J R b := headN hR C.j2 C.he2
  have e3b : e3 ∈ appN J R b := headN hR C.j3 C.he3
  have e1v1 : e1 ∈ appN J R v1 := lastN hR C.j1 (by rw [hs1]; rfl)
  have e2v2 : e2 ∈ appN J R v2 := lastN hR C.j2 (by rw [hs2]; rfl)
  have d1v1 : d1 ∈ appN J R v1 := headN hR j12 (by rw [r12]; rfl)
  have d2v2 : d2 ∈ appN J R v2 := lastN hR j12 (by rw [r12]; rfl)
  have f1v1 : f1 ∈ appN J R v1 := headN hR hw1 hf1
  have f2v2 : f2 ∈ appN J R v2 := headN hR hw2 hf2
  have f1v3 : f1 ∈ appN J R w1 := lastN hR hw1 (by rw [r1u]; rfl)
  have f2v3 : f2 ∈ appN J R w1 := lastN hR hw2 (by rw [r2u]; rfl)
  have m_d1 : d1 ∈ R v1 v2 := by rw [r12]; simp
  have m_d2 : d2 ∈ R v1 v2 := by rw [r12]; simp
  have m_d1' : d1 ∈ R v2 v1 := (mem_rev hR j12).2 m_d1
  have m_d2' : d2 ∈ R v2 v1 := (mem_rev hR j12).2 m_d2
  have m_e1 : e1 ∈ R b v1 := by rw [hs1]; simp
  have m_e1' : e1 ∈ R v1 b := (mem_rev hR C.j1).2 m_e1
  have m_e2 : e2 ∈ R b v2 := by rw [hs2]; simp
  have m_e2' : e2 ∈ R v2 b := (mem_rev hR C.j2).2 m_e2
  have m_f1 : f1 ∈ R v1 w1 := by rw [r1u]; simp
  have m_f2 : f2 ∈ R v2 w1 := by rw [r2u]; simp
  have m_e3 : e3 ∈ R b w1 := mem_of_head C.he3
  have h12d : d1 ≠ d2 := by
    have := (rung_ip hR j12).2.1; rw [r12] at this; simpa using this
  have hd12 : (R v1 v2).head? ≠ some d2 := by rw [r12]; simp [h12d]
  have hd21 : (R v2 v1).head? ≠ some d1 := by
    rw [rev hR j12, r12]; simp [Ne.symm h12d]
  obtain ⟨t3, ht3⟩ := head_cons C.he3
  have e3n : e3 ∉ appN J R w1 := fun h => C.f1a (adjN hR f1v3 h C.f1e)
  obtain ⟨g, rest, hrest⟩ : ∃ g rest, t3 = g :: rest := by
    rcases t3 with _ | ⟨g, rest⟩
    · exact absurd (lastN hR C.j3 (by rw [ht3]; rfl)) e3n
    · exact ⟨g, rest, rfl⟩
  rw [hrest] at ht3
  have m_g : g ∈ R b w1 := by rw [ht3]; simp
  have hge3 : g ≠ e3 := by
    have := (rung_ip hR C.j3).2.1; rw [ht3] at this
    intro h; rw [h] at this; simp at this
  have hg_head : (R b w1).head? ≠ some g := by rw [ht3]; simp [Ne.symm hge3]
  have e1A' := C.e1A
  have nX_e1 := C.e1X
  right; left
  refine ⟨hK, Or.inl ⟨hK, b, v1, w1, v2, Ne.symm hv1b, Ne.symm hv3b, Ne.symm hv2b, C.n13,
    C.n12, Ne.symm C.n23, by rw [hs1]; rfl, by rw [r1u]; rfl,
    by rw [rev hR hw2, r2u]; rfl, by rw [rev hR C.j2, hs2]; rfl⟩, d2, d1, g, ?_, ?_, ?_,
    ⟨ne_of_rungs hR C.j1 j12 (sne (Or.inl (Ne.symm hv1b)) (Or.inl (Ne.symm hv2b))) m_e1 m_d2,
     ne_of_rungs hR C.j2 j12 (sne (Or.inl (Ne.symm hv1b)) (Or.inl (Ne.symm hv2b))) m_e2 m_d1,
     C.f1e, C.f2e⟩, ?_, ?_, ?_⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨appVerts_of hR C.j1 m_e1, C.e1A, C.e1X⟩
    · exact ⟨appVerts_of hR j12 m_d2, d2A, d2X⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨appVerts_of hR C.j2 m_e2, C.e2B, C.e2X⟩
    · exact ⟨appVerts_of hR j12 m_d1, d1B, d1X⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨appVerts_of hR hw1 m_f1, C.f1X⟩
    · exact ⟨appVerts_of hR hw2 m_f2, C.f2X⟩
    · exact ⟨appVerts_of hR C.j3 m_e3, C.e3X⟩
  · refine ⟨adjN hR e1v1 d1v1 (ne_AB C.ABX C.e1A d1B d1X C.e1X),
      adjN hR e1b e2b (ne_AB C.ABX C.e1A C.e2B C.e2X C.e1X),
      adjN hR e1v1 f1v1 (Ne.symm (ne_X C.f1X C.e1X)),
      adjN hR e1b e3b (Ne.symm (ne_X C.e3X C.e1X)),
      adjN hR f2v2 d2v2 (ne_X C.f2X d2X),
      adjN hR f2v2 e2v2 (ne_X C.f2X C.e2X),
      a12.symm,
      C.h8 d2 d1 (appVerts_of hR j12 m_d2) (appVerts_of hR j12 m_d1) d2A d2X d1B d1X,
      adjN hR d2v2 e2v2 (ne_AB C.ABX d2A C.e2B C.e2X d2X),
      adjN hR d1v1 f1v1 (Ne.symm (ne_X C.f1X d1X)),
      adjN hR e2b e3b (Ne.symm (ne_X C.e3X C.e2X))⟩
  · refine ⟨nadj_at hR C.j1.symm j12 hv2b.symm m_e1' m_d2 (Or.inr hd12),
      nadj_disj hR C.j1 hw2 (Ne.symm hv2b) (Ne.symm hv3b) C.n12 C.n13 m_e1 m_f2,
      nadj_at hR j12 hw1 C.n23 m_d2 m_f1 (Or.inl hd12),
      nadj_disj hR j12 C.j3 hv1b C.n13 hv2b C.n23 m_d2 m_e3,
      nadj_at hR C.j2.symm j12.symm hv1b.symm m_e2' m_d1' (Or.inr hd21),
      nadj_disj hR C.j2 hw1 (Ne.symm hv1b) (Ne.symm hv3b) (Ne.symm C.n12) C.n23 m_e2 m_f1,
      nadj_at hR j12.symm hw2 C.n13 m_d1' m_f2 (Or.inl hd21),
      nadj_disj hR j12 C.j3 hv1b C.n13 hv2b C.n23 m_d1 m_e3, C.f1a, C.f2a⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ne_of_rungs hR C.j3 C.j1 (sne (Or.inr (Ne.symm C.n13)) (Or.inl (Ne.symm hv1b))) m_g m_e1,
        nadj_at hR C.j3 C.j1 (Ne.symm C.n13) m_g m_e1 (Or.inl hg_head)⟩
    · exact ⟨ne_of_rungs hR C.j3 j12 (sne (Or.inl (Ne.symm hv1b)) (Or.inl (Ne.symm hv2b))) m_g m_d2,
        nadj_disj hR C.j3 j12 (Ne.symm hv1b) (Ne.symm hv2b) (Ne.symm C.n13) (Ne.symm C.n23) m_g m_d2⟩
    · exact ⟨ne_of_rungs hR C.j3 C.j2 (sne (Or.inr (Ne.symm C.n23)) (Or.inl (Ne.symm hv2b))) m_g m_e2,
        nadj_at hR C.j3 C.j2 (Ne.symm C.n23) m_g m_e2 (Or.inl hg_head)⟩
    · exact ⟨ne_of_rungs hR C.j3 j12 (sne (Or.inl (Ne.symm hv1b)) (Or.inl (Ne.symm hv2b))) m_g m_d1,
        nadj_disj hR C.j3 j12 (Ne.symm hv1b) (Ne.symm hv2b) (Ne.symm C.n13) (Ne.symm C.n23) m_g m_d1⟩
theorem Cfg.caseD1 [Fintype V] [DecidableEq V] (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) (hs1 : R b v1 = [e1])
    (hs2 : R b v2 = [e2]) (jv1 : J.Adj v1 v3) (jv2 : J.Adj v2 v3) {d1 d2 g : V}
    (r1 : R v1 v3 = [d1]) (r2 : R v2 v3 = [d2]) (r3 : R b v3 = [e3, g]) (gX : g ∈ X)
    (d1B : d1 ∈ B) (d1X : d1 ∉ X) (d2A : d2 ∈ A) (d2X : d2 ∉ X)
    (N1 : ∀ y, J.Adj v1 y → y = b ∨ y = v3 ∨ (R v1 y).head? = some f1)
    (N2 : ∀ y, J.Adj v2 y → y = b ∨ y = v3 ∨ (R v2 y).head? = some f2)
    (N3 : ∀ y, J.Adj v3 y → y = v1 ∨ y = v2 ∨ y = b) :
    Out G J R X A B e1 e2 e3 f1 f2 := by
  have hR := C.app
  obtain ⟨hB1, hB2, a12⟩ := C.s1
  obtain ⟨w1, hw1, hf1⟩ := C.f1N
  obtain ⟨w2, hw2, hf2⟩ := C.f2N
  have hw1b : w1 ≠ b := by
    intro h; rw [h] at hf1; exact hB1 f1 ((mem_rev hR C.j1).1 (mem_of_head hf1)) C.f1X
  have hv1b : v1 ≠ b := C.j1.ne.symm
  have hv2b : v2 ≠ b := C.j2.ne.symm
  have hv3b : v3 ≠ b := C.j3.ne.symm
  rcases meet2 hR C.n12 hw1 hw2 hf1 hf2 a12 C.f1n C.f2n with ⟨hwa, hwb, r12⟩ | ⟨hw12, r1u, r2u⟩
  · 
    rw [hwa] at hw1 hf1
    have hcl := all_in_closed C.conn (S := {b}) (by simp)
      (C := {x | x = v1 ∨ x = v2 ∨ x = v3}) (b := v1) (Or.inl rfl) (by simp [hv1b]) (by
        intro x hx hxS y hxy hyS
        simp only [Finset.mem_singleton] at hyS
        rcases hx with rfl | rfl | rfl
        · rcases N1 y hxy with h | h | h
          · exact absurd h hyS
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (hd_uniq hR hxy hw1 h hf1))
        · rcases N2 y hxy with h | h | h
          · exact absurd h hyS
          · exact Or.inr (Or.inr h)
          · rw [hwb] at hw2 hf2; exact Or.inl (hd_uniq hR hxy hw2 h hf2)
        · rcases N3 y hxy with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h hyS)
    have hall : ∀ w, w = b ∨ w = v1 ∨ w = v2 ∨ w = v3 := by
      intro w
      by_cases h1 : w = b
      · exact Or.inl h1
      · exact Or.inr (hcl w (by simp [h1]))
    have hK : IsK4Graph J := k4_from4 (Ne.symm hv1b) (Ne.symm hv2b) (Ne.symm hv3b) C.n12 C.n13
      C.n23 hall C.j1 C.j2 C.j3 hw1 jv1 jv2
    right; right; right
    have r32 : R v3 v2 = [d2] := by rw [rev hR jv2, r2]; rfl
    have r2b : R v2 b = [e2] := by rw [rev hR C.j2, hs2]; rfl
    exact ⟨hK, ncard8 hR hK (w₁ := b) (w₂ := v1) (w₃ := v3) (w₄ := v2) (Ne.symm hv1b)
      (Ne.symm hv3b) (Ne.symm hv2b) C.n13 C.n12 (Ne.symm C.n23) hs1 r1 r32 r2b r12 r3⟩
  · subst hw12
    exfalso
    have hu3 : w1 ≠ v3 := C.f1meet jv1 r1 d1X hw1 hf1
    have hcl := all_in_closed C.conn (S := {b, w1}) Finset.card_le_two
      (C := {x | x = v1 ∨ x = v2 ∨ x = v3}) (b := v1) (Or.inl rfl) (by simp [hv1b, hw1.ne]) (by
        intro x hx hxS y hxy hyS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
        rcases hx with rfl | rfl | rfl
        · rcases N1 y hxy with h | h | h
          · exact absurd h hyS.1
          · exact Or.inr (Or.inr h)
          · exact absurd (hd_uniq hR hxy hw1 h hf1) hyS.2
        · rcases N2 y hxy with h | h | h
          · exact absurd h hyS.1
          · exact Or.inr (Or.inr h)
          · exact absurd (hd_uniq hR hxy hw2 h hf2) hyS.2
        · rcases N3 y hxy with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h hyS.1)
    obtain ⟨z, hz, hz1, hz2⟩ := three_nbrs C.conn w1 v1 v2 hw1.ne hw2.ne
    have hzb : z = b := by
      by_contra hzb
      rcases hcl z (by simp [hzb, hz.ne.symm]) with h | h | h
      · exact hz1 h
      · exact hz2 h
      · rw [h] at hz
        rcases N3 w1 hz.symm with h' | h' | h'
        · exact hw1.ne h'.symm
        · exact hw2.ne h'.symm
        · exact hw1b h'
    rw [hzb] at hz
    obtain ⟨h1, hh1⟩ := head_ex (rung_ne hR hz.symm)
    have e2A : e2 ∉ A := fun h => C.e2X (C.ABX e2 h C.e2B)
    have e1B : e1 ∉ B := fun h => C.e1X (C.ABX e1 C.e1A h)
    have h1A : h1 ∈ A := by
      by_contra h
      exact hw2.ne (sat_use hR C.satA C.j2 hz.symm C.he2 hh1 e2A h)
    have h1B : h1 ∈ B := by
      by_contra h
      exact hw1.ne (sat_use hR C.satB C.j1 hz.symm C.he1 hh1 e1B h)
    have h1X : h1 ∈ X := C.ABX h1 h1A h1B
    have m_g : g ∈ R b v3 := by rw [r3]; simp
    have m_d1 : d1 ∈ R v1 v3 := by rw [r1]; simp
    have m_e1 : e1 ∈ R b v1 := by rw [hs1]; simp
    have m_h1 : h1 ∈ R b w1 := mem_of_head hh1
    have m_f2 : f2 ∈ R v2 w1 := by rw [r2u]; simp
    have ghd : (R b v3).head? ≠ some g := by
      rw [r3]; simp only [List.head?_cons, ne_eq, Option.some.injEq]; intro h
      have := (rung_ip hR C.j3).2.1; rw [r3, h] at this; simp at this
    have gN : g ∈ appN J R v3 := lastN hR C.j3 (by rw [r3]; rfl)
    have d1N : d1 ∈ appN J R v3 := lastN hR jv1 (by rw [r1]; rfl)
    have d1N1 : d1 ∈ appN J R v1 := headN hR jv1 (by rw [r1]; rfl)
    have e1N1 : e1 ∈ appN J R v1 := lastN hR C.j1 (by rw [hs1]; rfl)
    have hp := ip4 (adjN hR gN d1N (ne_X gX d1X))
      (adjN hR d1N1 e1N1 (Ne.symm (ne_AB C.ABX C.e1A d1B d1X C.e1X)))
      (adjN hR (headN hR C.j1 C.he1) (headN hR hz.symm hh1) (Ne.symm (ne_X h1X C.e1X)))
      (nadj_at hR C.j3 C.j1 (Ne.symm C.n13) m_g m_e1 (Or.inl ghd))
      (nadj_at hR C.j3 hz.symm hu3.symm m_g m_h1 (Or.inl ghd))
      (nadj_disj hR jv1 hz.symm hv1b hw1.ne hv3b (Ne.symm hu3) m_d1 m_h1)
      (ne_X gX C.e1X)
      (ne_of_rungs hR C.j3 hz.symm (sne (Or.inr (Ne.symm hu3)) (Or.inl hw1b.symm)) m_g m_h1)
      (Ne.symm (ne_X h1X d1X))
    have := pen4 C.h9 hp (appVerts_of hR C.j3 m_g) (appVerts_of hR jv1 m_d1)
      (appVerts_of hR C.j1 m_e1) (appVerts_of hR hz.symm m_h1) gX d1X C.e1X h1X
      (appVerts_of hR hw2 m_f2) C.f2X
    rcases this with ⟨-, h⟩ | ⟨-, h⟩
    · rcases h with h | h
      · exact ne_of_rungs hR hw2 jv1 (sne (Or.inl C.n12.symm) (Or.inl C.n23)) m_f2 m_d1 h
      · exact nadj_disj hR hw2 jv1 C.n12.symm C.n23 hw1.ne.symm hu3 m_f2 m_d1 h
    · rcases h with h | h
      · exact ne_of_rungs hR hw2 C.j1 (sne (Or.inl hv2b) (Or.inl C.n12.symm)) m_f2 m_e1 h
      · exact nadj_disj hR hw2 C.j1 hv2b C.n12.symm hw1b hw1.ne.symm m_f2 m_e1 h
theorem k33_eps (hR : IsAppearance J G R) (φ : Fin 3 ⊕ Fin 3 → W) (hφi : Function.Injective φ)
    (hadj : ∀ s t, J.Adj (φ s) (φ t) ↔ K33.Adj s t) (ε : Fin 3 → Fin 3 → V)
    (hr : ∀ i j, R (φ (Sum.inl i)) (φ (Sum.inr j)) = [ε i j]) :
    (∀ i j k l, ε i j = ε k l → i = k ∧ j = l) ∧
    (∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l)) := by
  have jA : ∀ i j, J.Adj (φ (Sum.inl i)) (φ (Sum.inr j)) := fun i j => (hadj _ _).2 (by simp)
  have mem : ∀ i j, ε i j ∈ R (φ (Sum.inl i)) (φ (Sum.inr j)) := fun i j => by rw [hr]; simp
  have inj : ∀ i j k l, ε i j = ε k l → i = k ∧ j = l := by
    intro i j k l h
    have := same_edge hR (jA i j) (jA k l) (mem i j) (h ▸ mem k l)
    rcases sym2_cases this with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨Sum.inl_injective (hφi h1), Sum.inr_injective (hφi h2)⟩
    · exact absurd (hφi h1) Sum.inl_ne_inr
  refine ⟨inj, ?_⟩
  intro i j k l
  have hN1 : ∀ i j, ε i j ∈ appN J R (φ (Sum.inl i)) := fun i j => headN hR (jA i j) (by rw [hr]; rfl)
  have hN2 : ∀ i j, ε i j ∈ appN J R (φ (Sum.inr j)) := fun i j => lastN hR (jA i j) (by rw [hr]; rfl)
  by_cases hik : i = k
  · by_cases hjl : j = l
    · subst hik; subst hjl; simp
    · subst hik
      have hne : ε i j ≠ ε i l := fun h => hjl (inj _ _ _ _ h).2
      simp only [true_or, true_and, hjl, and_false, not_false_eq_true, iff_true]
      exact adjN hR (hN1 i j) (hN1 i l) hne
  · by_cases hjl : j = l
    · subst hjl
      have hne : ε i j ≠ ε k j := fun h => hik (inj _ _ _ _ h).1
      simp only [hik, or_true, true_and, false_and, not_false_eq_true, iff_true]
      exact adjN hR (hN2 i j) (hN2 k j) hne
    · simp only [hik, hjl, or_self, false_and, iff_false]
      exact nadj_disj hR (jA i j) (jA k l) (fun h => hik (Sum.inl_injective (hφi h)))
        (fun h => Sum.inl_ne_inr (hφi h)) (fun h => Sum.inr_ne_inl (hφi h))
        (fun h => hjl (Sum.inr_injective (hφi h))) (mem i j) (mem k l)
theorem k33_app (hR : IsAppearance J G R) (φ : Fin 3 ⊕ Fin 3 → W) (hφ : Function.Bijective φ)
    (hadj : ∀ s t, J.Adj (φ s) (φ t) ↔ K33.Adj s t) (ε : Fin 3 → Fin 3 → V)
    (hr : ∀ i j, R (φ (Sum.inl i)) (φ (Sum.inr j)) = [ε i j]) :
    ∀ a c, J.Adj a c → (R a c).length = 1 := by
  intro a c hac
  obtain ⟨s, rfl⟩ := hφ.2 a
  obtain ⟨t, rfl⟩ := hφ.2 c
  have hk := (hadj s t).1 hac
  rcases s with i | i <;> rcases t with j | j
  · simp at hk
  · rw [hr]; rfl
  · rw [rev hR hac.symm, hr]; rfl
  · simp at hk
theorem Cfg.caseD2 (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) (hs1 : R b v1 = [e1])
    (hs2 : R b v2 = [e2]) {v : W} (jv1 : J.Adj v1 v) (jv2 : J.Adj v2 v) (jv3 : J.Adj v v3)
    (hvb : v ≠ b) {d1 d2 g : V} (r1 : R v1 v = [d1]) (r2 : R v2 v = [d2]) (rg : R v v3 = [g])
    (rb3 : R b v3 = [e3]) (gX : g ∈ X) (d1B : d1 ∈ B) (d1X : d1 ∉ X) (d2A : d2 ∈ A)
    (d2X : d2 ∉ X)
    (N1 : ∀ y, J.Adj v1 y → y = b ∨ y = v ∨ (R v1 y).head? = some f1)
    (N2 : ∀ y, J.Adj v2 y → y = b ∨ y = v ∨ (R v2 y).head? = some f2)
    (Nv : ∀ y, J.Adj v y → y = v1 ∨ y = v2 ∨ y = v3) :
    Out G J R X A B e1 e2 e3 f1 f2 := by
  have hR := C.app
  obtain ⟨hB1, hB2, a12⟩ := C.s1
  obtain ⟨w1, hw1, hf1⟩ := C.f1N
  obtain ⟨w2, hw2, hf2⟩ := C.f2N
  have hw1b : w1 ≠ b := by
    intro h; rw [h] at hf1; exact hB1 f1 ((mem_rev hR C.j1).1 (mem_of_head hf1)) C.f1X
  have hv1b : v1 ≠ b := C.j1.ne.symm
  have hv2b : v2 ≠ b := C.j2.ne.symm
  have hv3b : v3 ≠ b := C.j3.ne.symm
  have hvv1 : v ≠ v1 := jv1.ne.symm
  have hvv2 : v ≠ v2 := jv2.ne.symm
  have hvv3 : v ≠ v3 := jv3.ne
  rcases meet2 hR C.n12 hw1 hw2 hf1 hf2 a12 C.f1n C.f2n with ⟨hwa, hwb, r12⟩ | ⟨hw12, r1u, r2u⟩
  · exfalso
    rw [hwa] at hw1 hf1
    rw [hwb] at hw2 hf2
    have hcl := all_in_closed C.conn (S := {b, v}) Finset.card_le_two
      (C := {x | x = v1 ∨ x = v2}) (b := v1) (Or.inl rfl) (by simp [hv1b, hvv1.symm]) (by
        intro x hx hxS y hxy hyS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
        rcases hx with rfl | rfl
        · rcases N1 y hxy with h | h | h
          · exact absurd h hyS.1
          · exact absurd h hyS.2
          · exact Or.inr (hd_uniq hR hxy hw1 h hf1)
        · rcases N2 y hxy with h | h | h
          · exact absurd h hyS.1
          · exact absurd h hyS.2
          · exact Or.inl (hd_uniq hR hxy hw2 h hf2))
    rcases hcl v3 (by simp [hv3b, hvv3.symm]) with h | h
    · exact C.n13 h.symm
    · exact C.n23 h.symm
  subst hw12
  have hu3 : w1 ≠ v3 := by
    intro h; rw [h] at hw1 r1u
    have f1N3 : f1 ∈ appN J R v3 := lastN hR hw1 (by rw [r1u]; rfl)
    have e3N3 : e3 ∈ appN J R v3 := lastN hR C.j3 (by rw [rb3]; rfl)
    exact C.f1a (adjN hR f1N3 e3N3 C.f1e)
  have huv : w1 ≠ v := C.f1meet jv1 r1 d1X hw1 hf1
  have hu1 : w1 ≠ v1 := hw1.ne.symm
  have hu2 : w1 ≠ v2 := hw2.ne.symm
  have m_e1 : e1 ∈ R b v1 := by rw [hs1]; simp
  have m_d1 : d1 ∈ R v1 v := by rw [r1]; simp
  have m_g : g ∈ R v v3 := by rw [rg]; simp
  have m_f2 : f2 ∈ R v2 w1 := by rw [r2u]; simp
  have e2A : e2 ∉ A := fun h => C.e2X (C.ABX e2 h C.e2B)
  have e1B : e1 ∉ B := fun h => C.e1X (C.ABX e1 C.e1A h)
  have Nb : ∀ y, J.Adj b y → y = v1 ∨ y = v2 ∨ y = v3 := by
    intro y hy
    by_contra hc
    push Not at hc
    obtain ⟨hy1, hy2, hy3⟩ := hc
    obtain ⟨h, hh⟩ := head_ex (rung_ne hR hy)
    have hA : h ∈ A := by
      by_contra hA; exact hy2 (sat_use hR C.satA C.j2 hy C.he2 hh e2A hA).symm
    have hB : h ∈ B := by
      by_contra hB; exact hy1 (sat_use hR C.satB C.j1 hy C.he1 hh e1B hB).symm
    have hX : h ∈ X := C.ABX h hA hB
    have m_h : h ∈ R b y := mem_of_head hh
    have hyv : y ≠ v → True := fun _ => trivial
    have triv : y = v → False := by
      intro e; rw [e] at hy hh
      have hN : h ∈ appN J R v := by
        have := hy; exact (by
          by_contra hn
          exact absurd (Nv b hy.symm) (by
            intro hc; rcases hc with hc | hc | hc
            · exact hv1b hc.symm
            · exact hv2b hc.symm
            · exact hv3b hc.symm))
      exact absurd hN (fun _ => by
        rcases Nv b hy.symm with hc | hc | hc
        · exact hv1b hc.symm
        · exact hv2b hc.symm
        · exact hv3b hc.symm)
    have nac : ¬ G.Adj h d1 := by
      intro hadj
      obtain ⟨t, ht1, ht2, -, -⟩ := adj_cross hR hy jv1 (sne (Or.inl hv1b.symm) (Or.inl hvb.symm))
        m_h m_d1 hadj
      rcases ht1 with e | e
      · rcases ht2 with e' | e'
        · exact hv1b (e'.symm.trans e)
        · exact hvb (e'.symm.trans e)
      · rcases ht2 with e' | e'
        · exact hy1 (e.symm.trans e')
        · exact triv (e.symm.trans e')
    have nad : ¬ G.Adj h g := by
      intro hadj
      obtain ⟨t, ht1, ht2, -, -⟩ := adj_cross hR hy jv3 (sne (Or.inl hvb.symm) (Or.inl hv3b.symm))
        m_h m_g hadj
      rcases ht1 with e | e
      · rcases ht2 with e' | e'
        · exact hvb (e'.symm.trans e)
        · exact hv3b (e'.symm.trans e)
      · rcases ht2 with e' | e'
        · exact triv (e.symm.trans e')
        · exact hy3 (e.symm.trans e')
    have hp := ip4 (adjN hR (headN hR hy hh) (headN hR C.j1 C.he1) (ne_X hX C.e1X))
      (adjN hR (lastN hR C.j1 (by rw [hs1]; rfl)) (headN hR jv1 (by rw [r1]; rfl))
        (ne_AB C.ABX C.e1A d1B d1X C.e1X))
      (adjN hR (lastN hR jv1 (by rw [r1]; rfl)) (headN hR jv3 (by rw [rg]; rfl))
        (Ne.symm (ne_X gX d1X)))
      nac nad (nadj_disj hR C.j1 jv3 hvb.symm hv3b.symm hvv1.symm C.n13 m_e1 m_g)
      (ne_X hX d1X)
      (ne_of_rungs hR hy jv3 (sne (Or.inl hvb.symm) (Or.inl hv3b.symm)) m_h m_g)
      (Ne.symm (ne_X gX C.e1X))
    have := pen4 C.h9 hp (appVerts_of hR hy m_h) (appVerts_of hR C.j1 m_e1)
      (appVerts_of hR jv1 m_d1) (appVerts_of hR jv3 m_g) hX C.e1X d1X gX
      (appVerts_of hR hw2 m_f2) C.f2X
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · rcases h with h | h
      · exact ne_of_rungs hR hw2 C.j1 (sne (Or.inl hv2b) (Or.inl C.n12.symm)) m_f2 m_e1 h
      · exact nadj_disj hR hw2 C.j1 hv2b C.n12.symm hw1b hu1 m_f2 m_e1 h
    · rcases h with h | h
      · exact ne_of_rungs hR hw2 jv3 (sne (Or.inl hvv2.symm) (Or.inl C.n23)) m_f2 m_g h
      · exact nadj_disj hR hw2 jv3 hvv2.symm C.n23 huv hu3 m_f2 m_g h
  have hcl := all_in_closed C.conn (S := {w1, v3}) Finset.card_le_two
    (C := {x | x = b ∨ x = v ∨ x = v1 ∨ x = v2}) (b := v1) (Or.inr (Or.inr (Or.inl rfl)))
    (by simp [hu1.symm, C.n13]) (by
      intro x hx hxS y hxy hyS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyS
      rcases hx with rfl | rfl | rfl | rfl
      · rcases Nb y hxy with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h hyS.2
      · rcases Nv y hxy with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd h hyS.2
      · rcases N1 y hxy with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (hd_uniq hR hxy hw1 h hf1) hyS.1
      · rcases N2 y hxy with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (hd_uniq hR hxy hw2 h hf2) hyS.1)
  have hall : ∀ w, w = b ∨ w = v ∨ w = w1 ∨ w = v1 ∨ w = v2 ∨ w = v3 := by
    intro w
    by_cases h1 : w = w1
    · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : w = v3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
    rcases hcl w (by simp [h1, h2]) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have nbu : ¬ J.Adj b w1 := by
    intro h; rcases Nb w1 h with h | h | h
    · exact hu1 h
    · exact hu2 h
    · exact hu3 h
  have nvu : ¬ J.Adj v w1 := by
    intro h; rcases Nv w1 h with h | h | h
    · exact hu1 h
    · exact hu2 h
    · exact hu3 h
  have nbv : ¬ J.Adj b v := by
    intro h; rcases Nv b h.symm with h | h | h
    · exact hv1b h.symm
    · exact hv2b h.symm
    · exact hv3b h.symm
  have ju3 : J.Adj w1 v3 := by
    obtain ⟨z, hz, hz1, hz2⟩ := three_nbrs C.conn w1 v1 v2 hw1.ne hw2.ne
    rcases hall z with h | h | h | h | h | h
    · rw [h] at hz; exact absurd hz.symm nbu
    · rw [h] at hz; exact absurd hz.symm nvu
    · rw [h] at hz; exact absurd hz (SimpleGraph.irrefl _)
    · exact absurd h hz1
    · exact absurd h hz2
    · rw [h] at hz; exact hz
  have n12 : ¬ J.Adj v1 v2 := by
    intro h; rcases N1 v2 h with h' | h' | h'
    · exact hv2b h'
    · exact hvv2 h'.symm
    · exact hu2 (hd_uniq hR h hw1 h' hf1).symm
  have n13 : ¬ J.Adj v1 v3 := by
    intro h; rcases N1 v3 h with h' | h' | h'
    · exact hv3b h'
    · exact hvv3 h'.symm
    · exact hu3 (hd_uniq hR h hw1 h' hf1).symm
  have n23 : ¬ J.Adj v2 v3 := by
    intro h; rcases N2 v3 h with h' | h' | h'
    · exact hv3b h'
    · exact hvv3 h'.symm
    · exact hu3 (hd_uniq hR h hw2 h' hf2).symm
  have nub : ¬ J.Adj w1 b := fun h => nbu h.symm
  have nuv : ¬ J.Adj w1 v := fun h => nvu h.symm
  have nvb : ¬ J.Adj v b := fun h => nbv h.symm
  have n21 : ¬ J.Adj v2 v1 := fun h => n12 h.symm
  have n31 : ¬ J.Adj v3 v1 := fun h => n13 h.symm
  have n32 : ¬ J.Adj v3 v2 := fun h => n23 h.symm
  let φ : Fin 3 ⊕ Fin 3 → W := Sum.elim ![b, v, w1] ![v1, v2, v3]
  have hφi : Function.Injective φ := by
    intro s t h
    rcases s with i | i <;> rcases t with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [φ] at h ⊢ <;>
      first
        | exact hvb.symm h | exact hvb h | exact hw1b.symm h | exact hw1b h
        | exact huv.symm h | exact huv h | exact hv1b.symm h | exact hv1b h
        | exact hv2b.symm h | exact hv2b h | exact hv3b.symm h | exact hv3b h
        | exact hvv1 h | exact hvv1.symm h | exact hvv2 h | exact hvv2.symm h
        | exact hvv3 h | exact hvv3.symm h | exact hu1 h | exact hu1.symm h
        | exact hu2 h | exact hu2.symm h | exact hu3 h | exact hu3.symm h
        | exact C.n12 h | exact C.n12.symm h | exact C.n13 h | exact C.n13.symm h
        | exact C.n23 h | exact C.n23.symm h
  have hφs : Function.Surjective φ := by
    intro w
    rcases hall w with h | h | h | h | h | h <;> rw [h]
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inl 1, rfl⟩
    · exact ⟨Sum.inl 2, rfl⟩
    · exact ⟨Sum.inr 0, rfl⟩
    · exact ⟨Sum.inr 1, rfl⟩
    · exact ⟨Sum.inr 2, rfl⟩
  have hadj : ∀ s t, J.Adj (φ s) (φ t) ↔ K33.Adj s t := by
    intro s t
    rcases s with i | i <;> rcases t with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [φ, C.j1, C.j2, C.j3, jv1.symm, jv2.symm, jv3, hw1.symm, hw2.symm, ju3,
        C.j1.symm, C.j2.symm, C.j3.symm, jv1, jv2, jv3.symm, hw1, hw2, ju3.symm, nbu, nvu, nbv,
        nub, nuv, nvb, n12, n13, n23, n21, n31, n32]
  have hK33 : IsK33Graph J := k33_of φ ⟨hφi, hφs⟩ hadj
  have hodd : Odd (R w1 v3).length := odd_par4 hR hw1.symm C.j1.symm C.j3 ju3
    (by rw [rev hR hw1, r1u]; rfl) (by rw [rev hR C.j1, hs1]; rfl) (by rw [rb3]; rfl)
  by_cases hl1 : (R w1 v3).length = 1
  · obtain ⟨k, hk⟩ : ∃ k, R w1 v3 = [k] := by
      rcases hq : R w1 v3 with _ | ⟨k, _ | ⟨k', t⟩⟩
      · rw [hq] at hl1; simp at hl1
      · exact ⟨k, rfl⟩
      · rw [hq] at hl1; simp at hl1
    let ε : Fin 3 → Fin 3 → V := ![![e1, e2, e3], ![d1, d2, g], ![f1, f2, k]]
    have q1 : R v v1 = [d1] := by rw [rev hR jv1, r1]; rfl
    have q2 : R v v2 = [d2] := by rw [rev hR jv2, r2]; rfl
    have q3 : R w1 v1 = [f1] := by rw [rev hR hw1, r1u]; rfl
    have q4 : R w1 v2 = [f2] := by rw [rev hR hw2, r2u]; rfl
    have hr : ∀ i j, R (φ (Sum.inl i)) (φ (Sum.inr j)) = [ε i j] := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [φ, ε, hs1, hs2, rb3, q1, q2, rg, q3, q4, hk]
    obtain ⟨einj, eadj⟩ := k33_eps hR φ hφi hadj ε hr
    have hnK4 : ¬ IsK4Graph J := by
      rintro ⟨e4⟩
      obtain ⟨e6⟩ := hK33
      have c4 := Fintype.card_congr e4.toEquiv
      have c6 := Fintype.card_congr e6.toEquiv
      simp at c4 c6
      omega
    right; right; left
    refine ⟨hK33, Or.inr ⟨hnK4, hK33, k33_app hR φ ⟨hφi, hφs⟩ hadj ε hr⟩, ε, einj, eadj, ?_, ?_, ?_⟩
    · intro x hx; simp only [ε, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp at hx
      rcases hx with rfl | rfl
      · exact ⟨appVerts_of hR C.j1 m_e1, C.e1A, C.e1X⟩
      · exact ⟨appVerts_of hR jv2 (by rw [r2]; simp), d2A, d2X⟩
    · intro x hx; simp only [ε, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp at hx
      rcases hx with rfl | rfl
      · exact ⟨appVerts_of hR C.j2 (by rw [hs2]; simp), C.e2B, C.e2X⟩
      · exact ⟨appVerts_of hR jv1 m_d1, d1B, d1X⟩
    · intro x hx; simp only [ε, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨appVerts_of hR C.j3 (by rw [rb3]; simp), C.e3X⟩
      · exact ⟨appVerts_of hR jv3 m_g, gX⟩
      · exact ⟨appVerts_of hR hw1 (by rw [r1u]; simp), C.f1X⟩
      · exact ⟨appVerts_of hR hw2 m_f2, C.f2X⟩
  · left
    refine ⟨Or.inl hK33, w1, v3, ju3, hodd, ?_⟩
    obtain ⟨m, hm⟩ := hodd
    omega
theorem Cfg.main [Fintype V] [DecidableEq V] (C : Cfg G J R X A B b v1 v2 v3 e1 e2 e3 f1 f2) :
    Out G J R X A B e1 e2 e3 f1 f2 := by
  have hR := C.app
  obtain ⟨hs1, x1, d1, jx1, hx1b, hd1, d1B, d1X, d1A, N1⟩ := C.s3
  obtain ⟨hs2, x2, d2, jx2, hx2b, hd2, d2A, d2X, d2B, N2⟩ := C.swap.s3
  have m1 : d1 ∈ appVerts J R := appVerts_of hR jx1 (mem_of_head hd1)
  have m2 : d2 ∈ appVerts J R := appVerts_of hR jx2 (mem_of_head hd2)
  have adj : G.Adj d2 d1 := C.h8 d2 d1 m2 m1 d2A d2X d1B d1X
  have d1n2 : d1 ∉ appN J R v2 := fun h => C.nob (headN hR jx1 hd1) h
  have d2n1 : d2 ∉ appN J R v1 := fun h => C.nob h (headN hR jx2 hd2)
  rcases meet2 hR C.n12 jx1 jx2 hd1 hd2 adj.symm d1n2 d2n1 with ⟨e1', e2', r12⟩ | ⟨e12, r1, r2⟩
  · rw [e1'] at jx1 N1
    rw [e2'] at N2
    exact C.caseS hs1 hs2 jx1 r12 d1B d1X d2A d2X N1 N2
  · subst e12
    have jv2 := jx2
    obtain ⟨y, hy, hy1, hy2⟩ := three_nbrs C.conn x1 v1 v2 jx1.ne jx2.ne
    obtain ⟨g, hg⟩ := head_ex (rung_ne hR hy)
    have S5 := fun {y' : W} {g' : V} (hy' : J.Adj x1 y') (h1 : y' ≠ v1) (h2 : y' ≠ v2)
      (hg' : (R x1 y').head? = some g') =>
      C.s5 hs1 hs2 jx1 jx2 hx1b r1 r2 d1X d1A d2A d2X d2B hy' h1 h2 hg'
    obtain ⟨gX, hc⟩ := S5 hy hy1 hy2 hg
    rcases hc with ⟨hyb, hv3, r3⟩ | ⟨hy3, hv3, rg, rb3⟩
    · subst hv3
      have N3 : ∀ y', J.Adj x1 y' → y' = v1 ∨ y' = v2 ∨ y' = b := by
        intro y' hy'
        by_cases h1 : y' = v1
        · exact Or.inl h1
        by_cases h2 : y' = v2
        · exact Or.inr (Or.inl h2)
        obtain ⟨g', hg'⟩ := head_ex (rung_ne hR hy')
        rcases (S5 hy' h1 h2 hg').2 with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact Or.inr (Or.inr h)
        · exact absurd rfl h
      exact C.caseD1 hs1 hs2 jx1 jx2 r1 r2 r3 gX d1B d1X d2A d2X N1 N2 N3
    · rw [hy3] at hy
      have Nv : ∀ y', J.Adj x1 y' → y' = v1 ∨ y' = v2 ∨ y' = v3 := by
        intro y' hy'
        by_cases h1 : y' = v1
        · exact Or.inl h1
        by_cases h2 : y' = v2
        · exact Or.inr (Or.inl h2)
        obtain ⟨g', hg'⟩ := head_ex (rung_ne hR hy')
        rcases (S5 hy' h1 h2 hg').2 with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact absurd h hv3
        · exact Or.inr (Or.inr h)
      exact C.caseD2 hs1 hs2 jx1 jx2 hy hx1b r1 r2 rg rb3 gX d1B d1X d2A d2X N1 N2 Nv
end c12
section fin
variable {V : Type*}
theorem mem_tail_or_head' {Q : List V} {y : V} (hy : y ∈ Q) : y ∈ Q.tail ∨ Q.head? = some y := by
  rcases Q with _ | ⟨a, t⟩
  · simp at hy
  · rcases List.mem_cons.1 hy with h | h
    · right; rw [h]; rfl
    · left; exact h
theorem mem_dropLast_or_last' {Q : List V} {y : V} (hy : y ∈ Q) :
    y ∈ Q.dropLast ∨ Q.getLast? = some y := by
  have hne : Q ≠ [] := List.ne_nil_of_mem hy
  rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at hy
  rcases hy with h | h
  · exact Or.inl h
  · right; rw [List.getLast?_eq_getLast hne, h]
theorem mem_tail_or_dropLast {Q : List V} (h2 : 2 ≤ Q.length) {y : V} (hy : y ∈ Q) :
    y ∈ Q.tail ∨ y ∈ Q.dropLast := by
  rcases Q with _ | ⟨a, _ | ⟨c, t⟩⟩
  · simp at hy
  · simp at h2
  · rcases List.mem_cons.1 hy with h | h
    · right; rw [h]; simp
    · left; exact h
end fin
end SPGT.S61iL
open StrongPerfectGraph.Main SPGT SPGT.S61iL
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Y : Set V) (Q : List V)
    (hS : SPGT.S61f.CoreSetting G J R Y Q)
    (b v₁ v₂ v₃ : W) (hb : SPGT.S61f.BConfig G J R Q b v₁ v₂ v₃) (f₁ f₂ : V)
    (hf₁ : SPGT.S61f.FGood G J R Q b v₃ v₁ f₁) (hf₂ : SPGT.S61f.FGood G J R Q b v₃ v₂ f₂)
    (hn₁ : ¬ (J.Adj v₁ v₂ ∧ R v₁ v₂ = [f₁])) (hn₂ : ¬ (J.Adj v₁ v₂ ∧ R v₁ v₂ = [f₂])) :
    SPGT.S61f.CoreOut G J R Y Q := by
  obtain ⟨hG, hJ, hR, hQ, hQ2, hQY, hYm, hX, hS1, hS2, heven, h8, h9⟩ := hS
  obtain ⟨⟨j1, j2, j3, n12, n13, n23, ⟨e1, he1, e1X1⟩, ⟨e2, he2, e2X2⟩⟩, ⟨e3, he3, e3X⟩⟩ := hb
  have hYQ : {y | y ∈ Q} = Y := Set.ext fun y => (hQY y).symm
  simp only [SPGT.S61.Xone, SPGT.S61.Xtwo, SPGT.S61.Ycomp, Set.mem_setOf_eq, hYQ] at e1X1 e2X2 e3X
  obtain ⟨f1N, f1X, f1E⟩ := hf₁
  obtain ⟨f2N, f2X, f2E⟩ := hf₂
  simp only [SPGT.S61.Ycomp, Set.mem_setOf_eq, hYQ] at f1X f2X
  have f1n : f₁ ∉ appN J R v₂ := by
    intro h; exact hn₁ (two_N hR n12 f1N h)
  have f2n : f₂ ∉ appN J R v₁ := by
    intro h; exact hn₂ (two_N hR n12 h f2N)
  have C : Cfg G J R {x | IsCompleteTo G x Y} {x | IsCompleteTo G x {y | y ∈ Q.tail}}
      {x | IsCompleteTo G x {y | y ∈ Q.dropLast}} b v₁ v₂ v₃ e1 e2 e3 f₁ f₂ :=
    { app := hR
      conn := hJ
      satA := hS1
      satB := hS2
      XA := fun x hx y hy => hx y ((hQY y).2 (List.mem_of_mem_tail hy))
      XB := fun x hx y hy => hx y ((hQY y).2 (List.dropLast_subset _ hy))
      ABX := fun x h1 h2 y hy => by
        rcases mem_tail_or_dropLast hQ2 ((hQY y).1 hy) with h | h
        · exact h1 y h
        · exact h2 y h
      h8 := fun x y hx hy a1 a2 a3 a4 => h8 x hx y hy a1 a2 a3 a4
      h9 := h9 Y (Or.inl rfl)
      j1 := j1
      j2 := j2
      j3 := j3
      n12 := n12
      n13 := n13
      n23 := n23
      he1 := he1
      he2 := he2
      he3 := he3
      e1A := e1X1.1
      e1X := e1X1.2
      e2B := e2X2.1
      e2X := e2X2.2
      e3X := e3X
      f1N := f1N
      f1X := f1X
      f1e := (f1E e3 he3).1
      f1a := (f1E e3 he3).2
      f2N := f2N
      f2X := f2X
      f2e := (f2E e3 he3).1
      f2a := (f2E e3 he3).2
      f1n := f1n
      f2n := f2n }
  have notQ : ∀ x ∈ appVerts J R, x ∉ Q := by
    intro x hx hq
    exact (hYm x ((hQY x).2 hq)).1 hx
  have toA : ∀ x, x ∈ appVerts J R ∧ x ∈ {x | IsCompleteTo G x {y | y ∈ Q.tail}} ∧
      x ∉ {x | IsCompleteTo G x Y} →
      x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y := by
    rintro x ⟨hx, hA, hXn⟩
    refine ⟨notQ x hx, fun y hy => hA y hy, ?_⟩
    intro y hy hadj
    apply hXn
    intro z hz
    rcases mem_tail_or_head' ((hQY z).1 hz) with h | h
    · exact hA z h
    · have : z = y := by
        have hy' : Q.head? = some y := hy
        rw [h] at hy'; exact Option.some_inj.1 hy'
      rw [this]; exact hadj
  have toB : ∀ x, x ∈ appVerts J R ∧ x ∈ {x | IsCompleteTo G x {y | y ∈ Q.dropLast}} ∧
      x ∉ {x | IsCompleteTo G x Y} →
      x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y := by
    rintro x ⟨hx, hB, hXn⟩
    refine ⟨notQ x hx, fun y hy => hB y hy, ?_⟩
    intro y hy hadj
    apply hXn
    intro z hz
    rcases mem_dropLast_or_last' ((hQY z).1 hz) with h | h
    · exact hB z h
    · have : z = y := by
        have hy' : Q.getLast? = some y := hy
        rw [h] at hy'; exact Option.some_inj.1 hy'
      rw [this]; exact hadj
  have toX : ∀ x, x ∈ appVerts J R ∧ x ∈ {x | IsCompleteTo G x Y} → x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y := by
    rintro x ⟨hx, hX'⟩
    exact ⟨notQ x hx, fun y hy => hX' y ((hQY y).2 hy)⟩
  rcases C.main with h | ⟨hK, hdeg, d₂, d₁, g, hA2, hB2, hX3, hne, hadj, hnadj, hg⟩ |
      ⟨hK, hdeg, ε, hinj, hεadj, hA2, hB2, hX4⟩ | h
  · exact Or.inl h
  · right; left
    refine ⟨hK, hdeg, e1, d₂, e2, d₁, f₁, f₂, e3, g, ?_, ?_, ?_, hne, hadj, hnadj, hg⟩
    · intro x hx; exact toA x (hA2 x hx)
    · intro x hx; exact toB x (hB2 x hx)
    · intro x hx; exact toX x (hX3 x hx)
  · right; right; left
    refine ⟨hK, hdeg, ε, hinj, hεadj, ?_, ?_, ?_⟩
    · intro x hx; exact toA x (hA2 x hx)
    · intro x hx; exact toB x (hB2 x hx)
    · intro x hx; exact toX x (hX4 x hx)
  · right; right; right; left; exact h
