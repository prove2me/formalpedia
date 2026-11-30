-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_c11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:44:13.852132+00:00
-- url     : https://prove2.me/submissions/e6878a60-7e1d-496f-8a79-a7998be23d01

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

set_option linter.unusedSectionVars false

namespace SPGT.S61fC11

open StrongPerfectGraph.Main SPGT SPGT.S61

section
variable {W V : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
  {R : W → W → List V}

theorem deg3 (hJ : IsThreeConn J) (w : W) :
    ∃ v₁ v₂ v₃, J.Adj w v₁ ∧ J.Adj w v₂ ∧ J.Adj w v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  classical
  by_contra hcon
  push Not at hcon
  let T : Finset W := Finset.univ.filter (fun v => J.Adj w v)
  have hT : T.card ≤ 2 := by
    by_contra hT
    push Not at hT
    obtain ⟨v₁, h1, v₂, h2, v₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
    exact h23 (hcon v₁ v₂ v₃ h1 h2 h3 h12 h13)
  have hc := hJ.2 T hT
  have hwT : w ∉ T := by simp [T]
  obtain ⟨z, hz⟩ : ∃ z, z ∉ T ∧ z ≠ w := by
    by_contra hz
    push Not at hz
    have : (Finset.univ : Finset W) ⊆ insert w T := by
      intro z _
      by_cases h : z ∈ T
      · exact Finset.mem_insert_of_mem h
      · rw [hz z h]; exact Finset.mem_insert_self _ _
    have := Finset.card_le_card this
    have h2 := Finset.card_insert_le w T
    have h4 := hJ.1
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨p⟩ := hc.preconnected ⟨w, by simpa using hwT⟩ ⟨z, by simpa using hz.1⟩
  cases p with
  | nil => exact hz.2 rfl
  | @cons _ x _ h _ =>
    rw [SimpleGraph.comap_adj] at h
    have hx := x.2
    simp only [Function.Embedding.subtype_apply] at h
    exact hx (by simp [T, h])
theorem nbr2 (hJ : IsThreeConn J) (w a b : W) : ∃ t, J.Adj w t ∧ t ≠ a ∧ t ≠ b := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 hJ w
  by_cases e1 : v₁ = a ∨ v₁ = b
  · by_cases e2 : v₂ = a ∨ v₂ = b
    · refine ⟨v₃, h3, ?_, ?_⟩ <;> rintro rfl <;> rcases e1 with rfl | rfl <;>
        rcases e2 with rfl | rfl <;> simp_all
    · push Not at e2; exact ⟨v₂, h2, e2.1, e2.2⟩
  · push Not at e1; exact ⟨v₁, h1, e1.1, e1.2⟩

theorem list_single {l : List V} {e : V} (hnd : l.Nodup) (h1 : l.head? = some e)
    (h2 : l.reverse.head? = some e) : l = [e] := by
  cases l with
  | nil => simp at h1
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil => rfl
    | cons b t' =>
      exfalso
      rw [List.head?_reverse, List.getLast?_cons_cons] at h2
      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? h2)

theorem rev_eq (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) : R v u = (R u v).reverse :=
  (hR.1 u v h).2

theorem mem_rev (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) {y : V} :
    y ∈ R v u ↔ y ∈ R u v := by rw [rev_eq hR h, List.mem_reverse]

theorem single (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) {e : V}
    (h1 : (R u v).head? = some e) (h2 : (R v u).head? = some e) : R u v = [e] :=
  list_single (hR.1 u v h).1.2.1 h1 (by rwa [← rev_eq hR h])

theorem head_ex (hR : IsAppearance J G R) {u v : W} (h : J.Adj u v) :
    ∃ e, (R u v).head? = some e := by
  cases hl : R u v with
  | nil => exact absurd hl (hR.1 u v h).1.1
  | cons a t => exact ⟨a, rfl⟩

theorem head_mem {u v : W} {e : V} (h : (R u v).head? = some e) : e ∈ R u v :=
  List.mem_of_mem_head? h

theorem same_edge' (hR : IsAppearance J G R) {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x)
    {z : V} (h1 : z ∈ R u v) (h2 : z ∈ R w x) : s(u, v) = s(w, x) := by
  by_contra h
  exact hR.2.1 u v w x huv hwx h z h1 h2

theorem no_adj (hR : IsAppearance J G R) {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x)
    (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x) {y z : V} (hy : y ∈ R u v)
    (hz : z ∈ R w x) : ¬ G.Adj y z :=
  hR.2.2.1 u v w x huv hwx h1 h2 h3 h4 y hy z hz

theorem at_common (hR : IsAppearance J G R) {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w)
    (hvw : v ≠ w) {y z : V} (hy : y ∈ R u v) (hz : z ∈ R u w) (hadj : G.Adj y z) :
    (R u v).head? = some y ∧ (R u w).head? = some z :=
  (hR.2.2.2.1 u v w huv huw hvw y hy z hz).mp hadj

theorem head_of_N (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) {y : V}
    (hy : y ∈ appN J R u) (hy2 : y ∈ R u v) : (R u v).head? = some y := by
  obtain ⟨v', hv', hh⟩ := hy
  rcases Sym2.eq_iff.mp (same_edge' hR hv' huv (head_mem hh) hy2) with ⟨-, h⟩ | ⟨h, -⟩
  · rw [← h]; exact hh
  · exact absurd h huv.ne

theorem sat_use {Z : Set V} (hS : Saturates J (appS R) (appN J R) Z) {u v w : W}
    (huv : J.Adj u v) (huw : J.Adj u w) {a c : V} (ha : (R u v).head? = some a)
    (hc : (R u w).head? = some c) (haZ : a ∉ Z) (hcZ : c ∉ Z) : v = w :=
  hS u v w huv huw (fun h => haZ (h ⟨⟨v, huv, ha⟩, head_mem ha⟩))
    (fun h => hcZ (h ⟨⟨w, huw, hc⟩, head_mem hc⟩))

theorem key2 : ∀ x y z : ZMod 2, x + z = 1 → y + z = 1 → x + y = 0 := by decide
theorem key3 : ∀ x y z : ZMod 2, x + y = 1 → y + z = 1 → x + z = 1 → False := by decide

theorem fix (hR : IsAppearance J G R) (hJ : IsThreeConn J) (Q : List V) (A B : Set V)
    (hsplit : ∀ u v w a c, J.Adj u v → J.Adj u w → v ≠ w → (R u v).head? = some a →
      (R u w).head? = some c → a ∉ Ycomp G Q → c ∉ Ycomp G Q →
      (a ∈ A ∧ c ∈ B) ∨ (a ∈ B ∧ c ∈ A))
    (hAB : ∀ x, x ∈ A → x ∈ B → False) (hA : ∀ x ∈ A, x ∉ Ycomp G Q)
    (h8 : ∀ x ∈ appVerts J R, ∀ y ∈ appVerts J R, x ∈ A → y ∈ B → G.Adj x y)
    (hthird : ∀ u p q r a c d, J.Adj u p → J.Adj u q → J.Adj u r → r ≠ p → r ≠ q →
      (R u p).head? = some a → a ∈ A → (R u q).head? = some c → c ∈ B →
      (R u r).head? = some d → d ∈ Ycomp G Q)
    (b v₁ v₂ v₃ : W) (hb₁ : J.Adj b v₁) (hb₂ : J.Adj b v₂) (hb₃ : J.Adj b v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e₁ e₂ e₃ : V) (he₁ : (R b v₁).head? = some e₁) (he₁A : e₁ ∈ A)
    (he₂ : (R b v₂).head? = some e₂) (he₂B : e₂ ∈ B)
    (he₃ : (R b v₃).head? = some e₃) (he₃X : e₃ ∈ Ycomp G Q)
    (hfail : ∀ f, ¬ SPGT.S61f.FGood G J R Q b v₃ v₁ f) :
    ∃ w, J.Adj v₂ v₁ ∧ J.Adj v₂ w ∧ w ≠ v₁ ∧ w ≠ b ∧ (∃ h, (R v₂ v₁).head? = some h ∧ h ∈ A) ∧
      (R v₂ b).head? = some e₂ ∧ (∃ d, (R v₂ w).head? = some d ∧ d ∈ Ycomp G Q) ∧
      (∃ f, SPGT.S61f.FGood G J R Q v₂ w v₁ f) ∧ (∃ f, SPGT.S61f.FGood G J R Q v₂ w b f) := by
  -- the X-edges at v₁ (claim (11): such an edge meets e₃, hence is b₁b₃)
  have xedge : ∀ u f, J.Adj v₁ u → (R v₁ u).head? = some f → f ∈ Ycomp G Q →
      u = v₃ ∧ R v₁ v₃ = [f] ∧ R b v₃ = [e₃] := by
    intro u f hu hf hfX
    have hh : ¬ ∀ e, (R b v₃).head? = some e → f ≠ e ∧ ¬ G.Adj f e :=
      fun h => hfail f ⟨⟨u, hu, hf⟩, hfX, h⟩
    have hor : f = e₃ ∨ G.Adj f e₃ := by
      by_contra hc
      push Not at hc
      exact hh (fun e he => by
        rw [he₃] at he
        obtain rfl := Option.some.inj he
        exact hc)
    have hfm : f ∈ R v₁ u := head_mem hf
    have he3m : e₃ ∈ R b v₃ := head_mem he₃
    rcases hor with rfl | hadj
    · exfalso
      rcases Sym2.eq_iff.mp (same_edge' hR hu hb₃ hfm he3m) with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hb₁.ne h1.symm
      · exact h13 h1
    · by_cases hub : u = b
      · exfalso
        rw [hub] at hu hfm
        have hfm' : f ∈ R b v₁ := (mem_rev hR hu).mpr hfm
        have := (at_common hR hb₁ hb₃ h13 hfm' he3m hadj).1
        rw [he₁] at this
        obtain rfl := Option.some.inj this
        exact hA _ he₁A hfX
      by_cases huv3 : u = v₃
      · rw [huv3] at hu hfm hf
        have hfm' : f ∈ R v₃ v₁ := (mem_rev hR hu).mpr hfm
        have he3m' : e₃ ∈ R v₃ b := (mem_rev hR hb₃).mpr he3m
        obtain ⟨h1, h2⟩ := at_common hR hu.symm hb₃.symm hb₁.ne.symm hfm' he3m' hadj
        exact ⟨huv3, single hR hu hf h1, single hR hb₃ he₃ h2⟩
      · exact absurd hadj (no_adj hR hu hb₃ hb₁.ne.symm h13 hub huv3 hfm he3m)
  have nonX : ∀ u c, J.Adj v₁ u → u ≠ v₃ → (R v₁ u).head? = some c → c ∉ Ycomp G Q :=
    fun u c hu hne hc hX => hne (xedge u c hu hc hX).1
  have pick : ∀ ui uj uk ci cj ck, J.Adj v₁ ui → J.Adj v₁ uj → J.Adj v₁ uk → ui ≠ uj →
      ui ≠ uk → uj ≠ uk → (R v₁ ui).head? = some ci → (R v₁ uj).head? = some cj →
      (R v₁ uk).head? = some ck → ci ∈ Ycomp G Q →
      (∃ f, R v₁ v₃ = [f] ∧ f ∈ Ycomp G Q ∧ R b v₃ = [e₃] ∧ J.Adj v₁ v₃) ∧
        ∃ u h, J.Adj v₁ u ∧ u ≠ v₃ ∧ (R v₁ u).head? = some h ∧ h ∈ A := by
    intro ui uj uk ci cj ck ai aj ak hij hik hjk hci hcj hck hX
    obtain ⟨hui, hf, hb3'⟩ := xedge ui ci ai hci hX
    refine ⟨⟨ci, hf, hX, hb3', hui ▸ ai⟩, ?_⟩
    have hj := nonX uj cj aj (fun h => hij (hui.trans h.symm)) hcj
    have hk := nonX uk ck ak (fun h => hik (hui.trans h.symm)) hck
    rcases hsplit v₁ uj uk cj ck aj ak hjk hcj hck hj hk with ⟨hA', -⟩ | ⟨-, hA'⟩
    · exact ⟨uj, cj, aj, fun h => hij (hui.trans h.symm), hcj, hA'⟩
    · exact ⟨uk, ck, ak, fun h => hik (hui.trans h.symm), hck, hA'⟩
  obtain ⟨u₁, u₂, u₃, a1, a2, a3, h12', h13', h23'⟩ := deg3 hJ v₁
  obtain ⟨c₁, hc₁⟩ := head_ex hR a1
  obtain ⟨c₂, hc₂⟩ := head_ex hR a2
  obtain ⟨c₃, hc₃⟩ := head_ex hR a3
  have hpick : (∃ f, R v₁ v₃ = [f] ∧ f ∈ Ycomp G Q ∧ R b v₃ = [e₃] ∧ J.Adj v₁ v₃) ∧
      ∃ u h, J.Adj v₁ u ∧ u ≠ v₃ ∧ (R v₁ u).head? = some h ∧ h ∈ A := by
    by_cases x1 : c₁ ∈ Ycomp G Q
    · exact pick u₁ u₂ u₃ c₁ c₂ c₃ a1 a2 a3 h12' h13' h23' hc₁ hc₂ hc₃ x1
    by_cases x2 : c₂ ∈ Ycomp G Q
    · exact pick u₂ u₁ u₃ c₂ c₁ c₃ a2 a1 a3 (Ne.symm h12') h23' h13' hc₂ hc₁ hc₃ x2
    by_cases x3 : c₃ ∈ Ycomp G Q
    · exact pick u₃ u₁ u₂ c₃ c₁ c₂ a3 a1 a2 (Ne.symm h13') (Ne.symm h23') h12' hc₃ hc₁ hc₂ x3
    exfalso
    have s12 := hsplit v₁ u₁ u₂ c₁ c₂ a1 a2 h12' hc₁ hc₂ x1 x2
    have s13 := hsplit v₁ u₁ u₃ c₁ c₃ a1 a3 h13' hc₁ hc₃ x1 x3
    have s23 := hsplit v₁ u₂ u₃ c₂ c₃ a2 a3 h23' hc₂ hc₃ x2 x3
    rcases s12 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases s13 with ⟨q1, q3⟩ | ⟨q1, q3⟩ <;>
      rcases s23 with ⟨r2, r3⟩ | ⟨r2, r3⟩ <;>
      first
        | exact hAB _ ‹c₁ ∈ A› ‹c₁ ∈ B› | exact hAB _ ‹c₂ ∈ A› ‹c₂ ∈ B›
        | exact hAB _ ‹c₃ ∈ A› ‹c₃ ∈ B›
  obtain ⟨⟨f, hfv, hfX, hb3', hv13⟩, u, h1, hu, huv3, hh1, hh1A⟩ := hpick
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have p1 := hcol b v₁ hb₁
  have p2 := hcol v₁ v₃ hv13
  have p3 := hcol b v₃ hb₃
  rw [hfv] at p2
  rw [hb3'] at p3
  simp only [List.length_singleton, Nat.cast_one] at p2 p3
  have hB1even : ((R b v₁).length : ZMod 2) = 0 := by rw [← p1]; exact key2 _ _ _ p3 p2
  have hadj := h8 h1 ⟨v₁, u, hu, head_mem hh1⟩ e₂ ⟨b, v₂, hb₂, head_mem he₂⟩ hh1A he₂B
  have huv2 : u = v₂ := by
    by_contra hne
    by_cases hub : u = b
    · rw [hub] at hu hh1
      have hm : h1 ∈ R b v₁ := (mem_rev hR hu).mpr (head_mem hh1)
      have := (at_common hR hb₁ hb₂ h12 hm (head_mem he₂) hadj).1
      have hs := single hR hb₁ this hh1
      rw [hs] at hB1even
      simp at hB1even
    · exact no_adj hR hu hb₂ hb₁.ne.symm h12 hub hne (head_mem hh1) (head_mem he₂) hadj
  rw [huv2] at hu hh1
  have hm : h1 ∈ R v₂ v₁ := (mem_rev hR hu).mpr (head_mem hh1)
  have he2m : e₂ ∈ R v₂ b := (mem_rev hR hb₂).mpr (head_mem he₂)
  obtain ⟨hh1', he2'⟩ := at_common hR hu.symm hb₂.symm hb₁.ne.symm hm he2m hadj
  have hB2 : R b v₂ = [e₂] := single hR hb₂ he₂ he2'
  obtain ⟨w, hw, hw1, hwb⟩ := nbr2 hJ v₂ v₁ b
  obtain ⟨d, hd⟩ := head_ex hR hw
  have hdX : d ∈ Ycomp G Q :=
    hthird v₂ v₁ b w h1 e₂ d hu.symm hb₂.symm hw hw1 hwb hh1' hh1A he2' he₂B hd
  have tri : w = v₃ → R v₂ w = [d] → False := by
    intro hwv3 hs
    have q1 := hcol b v₂ hb₂
    have q2 := hcol v₂ w hw
    rw [hB2] at q1
    rw [hs] at q2
    rw [hwv3] at q2
    simp only [List.length_singleton, Nat.cast_one] at q1 q2
    exact key3 _ _ _ q1 q2 p3
  have hdm : d ∈ R v₂ w := head_mem hd
  refine ⟨w, hu.symm, hw, hw1, hwb, ⟨h1, hh1', hh1A⟩, he2', ⟨d, hd, hdX⟩,
    ⟨f, ⟨v₃, hv13, by rw [hfv]; rfl⟩, hfX, ?_⟩, ⟨e₃, ⟨v₃, hb₃, he₃⟩, he₃X, ?_⟩⟩
  · intro e he
    rw [hd] at he
    obtain rfl := Option.some.inj he
    have hfm : f ∈ R v₁ v₃ := by rw [hfv]; simp
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases Sym2.eq_iff.mp (same_edge' hR hv13 hw hfm hdm) with ⟨h1', -⟩ | ⟨h1', -⟩
      · exact h12 h1'
      · exact hw1 h1'.symm
    · intro hadj'
      by_cases hwv3 : w = v₃
      · have hw' : J.Adj v₂ v₃ := hwv3 ▸ hw
        have hdm3 : d ∈ R v₂ v₃ := hwv3 ▸ hdm
        have hd3 : (R v₂ v₃).head? = some d := hwv3 ▸ hd
        have hfm' := (mem_rev hR hv13).mpr hfm
        have hdm' := (mem_rev hR hw').mpr hdm3
        have := (at_common hR hv13.symm hw'.symm h12 hfm' hdm' hadj').2
        exact tri hwv3 (by rw [hwv3]; exact single hR hw' hd3 this)
      · exact no_adj hR hv13 hw h12 (Ne.symm hw1) (Ne.symm h23) (Ne.symm hwv3) hfm hdm hadj'
  · intro e he
    rw [hd] at he
    obtain rfl := Option.some.inj he
    have he3m : e₃ ∈ R b v₃ := head_mem he₃
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases Sym2.eq_iff.mp (same_edge' hR hb₃ hw he3m hdm) with ⟨h1', -⟩ | ⟨h1', -⟩
      · exact hb₂.ne h1'
      · exact hwb h1'.symm
    · intro hadj'
      by_cases hwv3 : w = v₃
      · have hw' : J.Adj v₂ v₃ := hwv3 ▸ hw
        have hdm3 : d ∈ R v₂ v₃ := hwv3 ▸ hdm
        have hd3 : (R v₂ v₃).head? = some d := hwv3 ▸ hd
        have he3m' := (mem_rev hR hb₃).mpr he3m
        have hdm' := (mem_rev hR hw').mpr hdm3
        have := (at_common hR hb₃.symm hw'.symm hb₂.ne he3m' hdm' hadj').2
        exact tri hwv3 (by rw [hwv3]; exact single hR hw' hd3 this)
      · exact no_adj hR hb₃ hw hb₂.ne (Ne.symm hwb) (Ne.symm h23) (Ne.symm hwv3) he3m hdm hadj'

end

end SPGT.S61fC11

open StrongPerfectGraph.Main SPGT SPGT.S61 SPGT.S61fC11

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V) (Y : Set V) (Q : List V)
    (hS : SPGT.S61f.CoreSetting G J R Y Q) :
    SPGT.S61f.CoreOut G J R Y Q ∨
      ∃ b v₁ v₂ v₃ : W, SPGT.S61f.BConfig G J R Q b v₁ v₂ v₃ ∧
        (∃ f₁, SPGT.S61f.FGood G J R Q b v₃ v₁ f₁) ∧ ∃ f₂, SPGT.S61f.FGood G J R Q b v₃ v₂ f₂ := by
  right
  obtain ⟨_hG, hJ, hR, _hQ, hQ2, hQY, _hYm, hX, hS1, hS2, _heven, h8, _h9⟩ := hS
  have hYQ : Y = {y | y ∈ Q} := Set.ext hQY
  subst hYQ
  have mQ : ∀ y ∈ Q, y ∈ Q.tail ∨ y ∈ Q.dropLast := by
    intro y hy
    match Q, hQ2, hy with
    | a :: b :: r, _, hy =>
      rcases List.mem_cons.mp hy with rfl | hy
      · right; simp
      · left; simpa using hy
  have CTD : ∀ x, IsCompleteTo G x {y | y ∈ Q.tail} → IsCompleteTo G x {y | y ∈ Q.dropLast} →
      x ∈ Ycomp G Q := fun x h1 h2 y hy => (mQ y hy).elim (h1 y) (h2 y)
  have hsplit : ∀ u v w a c, J.Adj u v → J.Adj u w → v ≠ w → (R u v).head? = some a →
      (R u w).head? = some c → a ∉ Ycomp G Q → c ∉ Ycomp G Q →
      (a ∈ Xone G Q ∧ c ∈ Xtwo G Q) ∨ (a ∈ Xtwo G Q ∧ c ∈ Xone G Q) := by
    intro u v w a c huv huw hvw ha hc haX hcX
    by_cases ta : IsCompleteTo G a {y | y ∈ Q.tail} <;>
      by_cases tc : IsCompleteTo G c {y | y ∈ Q.tail}
    · exfalso
      exact hvw (sat_use hS2 huv huw ha hc (fun h => haX (CTD a ta h)) (fun h => hcX (CTD c tc h)))
    · left
      refine ⟨⟨ta, haX⟩, ⟨?_, hcX⟩⟩
      by_contra td
      exact hvw (sat_use hS2 huv huw ha hc (fun h => haX (CTD a ta h)) td)
    · right
      refine ⟨⟨?_, haX⟩, ⟨tc, hcX⟩⟩
      by_contra td
      exact hvw (sat_use hS2 huv huw ha hc td (fun h => hcX (CTD c tc h)))
    · exfalso
      exact hvw (sat_use hS1 huv huw ha hc ta tc)
  have hsplit' : ∀ u v w a c, J.Adj u v → J.Adj u w → v ≠ w → (R u v).head? = some a →
      (R u w).head? = some c → a ∉ Ycomp G Q → c ∉ Ycomp G Q →
      (a ∈ Xtwo G Q ∧ c ∈ Xone G Q) ∨ (a ∈ Xone G Q ∧ c ∈ Xtwo G Q) := by
    intro u v w a c huv huw hvw ha hc haX hcX
    exact (hsplit u v w a c huv huw hvw ha hc haX hcX).symm
  have hAB : ∀ x, x ∈ Xone G Q → x ∈ Xtwo G Q → False :=
    fun x h1 h2 => h1.2 (CTD x h1.1 h2.1)
  have hthird : ∀ u p q r a c d, J.Adj u p → J.Adj u q → J.Adj u r → r ≠ p → r ≠ q →
      (R u p).head? = some a → a ∈ Xone G Q → (R u q).head? = some c → c ∈ Xtwo G Q →
      (R u r).head? = some d → d ∈ Ycomp G Q := by
    intro u p q r a c d hp hq hr hrp hrq ha haA hc hcB hd
    by_contra hdX
    by_cases td : IsCompleteTo G d {y | y ∈ Q.tail}
    · exact hrp (sat_use hS2 hr hp hd ha (fun h => hdX (CTD d td h))
        (fun h => haA.2 (CTD a haA.1 h)))
    · exact hrq (sat_use hS1 hr hq hd hc td (fun h => hcB.2 (CTD c h hcB.1)))
  have hthird' : ∀ u p q r a c d, J.Adj u p → J.Adj u q → J.Adj u r → r ≠ p → r ≠ q →
      (R u p).head? = some a → a ∈ Xtwo G Q → (R u q).head? = some c → c ∈ Xone G Q →
      (R u r).head? = some d → d ∈ Ycomp G Q :=
    fun u p q r a c d hp hq hr hrp hrq ha haA hc hcB hd =>
      hthird u q p r c a d hq hp hr hrq hrp hc hcB ha haA hd
  have h8a : ∀ x ∈ appVerts J R, ∀ y ∈ appVerts J R, x ∈ Xone G Q → y ∈ Xtwo G Q → G.Adj x y :=
    fun x hx y hy h1 h2 => h8 x hx y hy h1.1 h1.2 h2.1 h2.2
  have h8b : ∀ x ∈ appVerts J R, ∀ y ∈ appVerts J R, x ∈ Xtwo G Q → y ∈ Xone G Q → G.Adj x y :=
    fun x hx y hy h1 h2 => (h8 y hy x hx h2.1 h2.2 h1.1 h1.2).symm
  -- a branch-vertex with two edges not in X
  have hX' := hX
  unfold Saturates at hX'
  push Not at hX'
  obtain ⟨u, v, w, huv, huw, hnv, hnw, hvw⟩ := hX'
  obtain ⟨a, ⟨haN, haS⟩, haZ⟩ := Set.not_subset.mp hnv
  obtain ⟨c, ⟨hcN, hcS⟩, hcZ⟩ := Set.not_subset.mp hnw
  have ha := head_of_N hR huv haN haS
  have hc := head_of_N hR huw hcN hcS
  have finish : ∀ b v₁ v₂ e₁ e₂, J.Adj b v₁ → J.Adj b v₂ → v₁ ≠ v₂ →
      (R b v₁).head? = some e₁ → e₁ ∈ Xone G Q → (R b v₂).head? = some e₂ → e₂ ∈ Xtwo G Q →
      ∃ b v₁ v₂ v₃ : W, SPGT.S61f.BConfig G J R Q b v₁ v₂ v₃ ∧
        (∃ f₁, SPGT.S61f.FGood G J R Q b v₃ v₁ f₁) ∧
        ∃ f₂, SPGT.S61f.FGood G J R Q b v₃ v₂ f₂ := by
    intro b v₁ v₂ e₁ e₂ hb₁ hb₂ h12 he₁ he₁A he₂ he₂B
    obtain ⟨v₃, hb₃, h31, h32⟩ := nbr2 hJ b v₁ v₂
    obtain ⟨e₃, he₃⟩ := head_ex hR hb₃
    have he₃X := hthird b v₁ v₂ v₃ e₁ e₂ e₃ hb₁ hb₂ hb₃ h31 h32 he₁ he₁A he₂ he₂B he₃
    by_cases H1 : ∃ f, SPGT.S61f.FGood G J R Q b v₃ v₁ f
    · by_cases H2 : ∃ f, SPGT.S61f.FGood G J R Q b v₃ v₂ f
      · exact ⟨b, v₁, v₂, v₃, ⟨⟨hb₁, hb₂, hb₃, h12, Ne.symm h31, Ne.symm h32, ⟨e₁, he₁, he₁A⟩,
          ⟨e₂, he₂, he₂B⟩⟩, ⟨e₃, he₃, he₃X⟩⟩, H1, H2⟩
      · obtain ⟨w, hw21, hw, hw1, hwb, ⟨h, hh, hhA⟩, he1', ⟨d, hd, hdX⟩, F1, F2⟩ :=
          fix hR hJ Q (Xtwo G Q) (Xone G Q) hsplit' (fun x h1 h2 => hAB x h2 h1)
            (fun x hx => hx.2) h8b hthird' b v₂ v₁ v₃ hb₂ hb₁ hb₃ (Ne.symm h12) (Ne.symm h32)
            (Ne.symm h31) e₂ e₁ e₃ he₂ he₂B he₁ he₁A he₃ he₃X (fun f hf => H2 ⟨f, hf⟩)
        exact ⟨v₁, b, v₂, w, ⟨⟨hb₁.symm, hw21, hw, hb₂.ne, Ne.symm hwb, Ne.symm hw1,
          ⟨e₁, he1', he₁A⟩, ⟨h, hh, hhA⟩⟩, ⟨d, hd, hdX⟩⟩, F2, F1⟩
    · obtain ⟨w, hw21, hw, hw1, hwb, ⟨h, hh, hhA⟩, he2', ⟨d, hd, hdX⟩, F1, F2⟩ :=
        fix hR hJ Q (Xone G Q) (Xtwo G Q) hsplit hAB (fun x hx => hx.2) h8a hthird
          b v₁ v₂ v₃ hb₁ hb₂ hb₃ h12 (Ne.symm h31) (Ne.symm h32) e₁ e₂ e₃ he₁ he₁A he₂ he₂B
          he₃ he₃X (fun f hf => H1 ⟨f, hf⟩)
      exact ⟨v₂, v₁, b, w, ⟨⟨hw21, hb₂.symm, hw, hb₁.ne.symm, Ne.symm hw1, Ne.symm hwb,
        ⟨h, hh, hhA⟩, ⟨e₂, he2', he₂B⟩⟩, ⟨d, hd, hdX⟩⟩, F1, F2⟩
  rcases hsplit u v w a c huv huw hvw ha hc haZ hcZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact finish u v w a c huv huw hvw ha h1 hc h2
  · exact finish u w v c a huw huv (Ne.symm hvw) hc h2 ha h1
