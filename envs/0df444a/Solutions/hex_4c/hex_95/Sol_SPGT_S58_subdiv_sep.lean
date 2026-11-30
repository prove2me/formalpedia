-- Prove2me | solution 1 for SPGT.S58.subdiv_sep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:38:24.551753+00:00
-- url     : https://prove2.me/submissions/30400b82-5ad7-4e4d-9275-60f44a6bf8d9

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision
open StrongPerfectGraph.LineGraph SPGT
namespace S58hA
theorem mem_tel {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  unfold trackEdgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simp [List.getElem_zip]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(p[i], p[i + 1]), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]
theorem tel_length {U : Type*} (p : List U) : (trackEdgeList p).length = p.length - 1 := by
  simp [trackEdgeList]
theorem tel_getElem {U : Type*} (p : List U) (i : ℕ) (h : i < (trackEdgeList p).length) :
    (trackEdgeList p)[i] = s(p[i]'(by rw [tel_length] at h; omega), p[i + 1]'(by rw [tel_length] at h; omega)) := by
  simp [trackEdgeList, List.getElem_zip]
theorem tel_head {U : Type*} (p : List U) (h : 2 ≤ p.length) :
    (trackEdgeList p).head? = some s(p[0], p[1]) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [tel_length]; omega), tel_getElem]
theorem tel_last {U : Type*} (p : List U) (h : 2 ≤ p.length) :
    (trackEdgeList p).getLast? = some s(p[p.length - 2], p[p.length - 1]) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [tel_length]; omega), tel_getElem]
  simp only [tel_length]
  congr 3; omega
theorem mem_tel_inner {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ (trackEdgeList p).tail.dropLast ↔
      ∃ (i : ℕ) (h : i + 2 < p.length), 0 < i ∧ e = s(p[i], p[i + 1]) := by
  rw [List.mem_iff_getElem]
  simp only [List.length_dropLast, List.length_tail, tel_length, List.getElem_dropLast,
    List.getElem_tail]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [tel_getElem]
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨i - 1, by omega, ?_⟩
    rw [tel_getElem]
    congr 2 <;> congr 1 <;> omega
theorem mem_tel_rev {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p.reverse ↔ e ∈ trackEdgeList p := by
  rw [mem_tel, mem_tel]
  simp only [List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega
theorem zmod2_ne {a b : ZMod 2} (h : a ≠ b) : b = a + 1 := by
  revert a b; decide
theorem zmod2_three {a b c : ZMod 2} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : False := by
  revert a b c; decide
theorem col_chain {U : Type*} (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (p : List U) (hp : p.IsChain H.Adj) :
    ∀ i (hi : i < p.length), col p[i] = col (p[0]'(by omega)) + i := by
  intro i hi
  induction i with
  | zero => simp
  | succ n ih =>
    have h := List.isChain_iff_getElem.mp hp n hi
    rw [zmod2_ne (hcol _ _ h), ih (by omega)]
    push_cast; ring
theorem rtg_track {U : Type*} (R : U → U → Prop) (hsymm : ∀ a b, R a b → R b a)
    (hirr : ∀ a, ¬ R a a) {x y : U} (h : Relation.ReflTransGen R x y) :
    ∃ q : List U, q.Nodup ∧ q.IsChain R ∧ q.head? = some x ∧ q.getLast? = some y := by
  classical
  let G' := SimpleGraph.fromRel R
  have hr : G'.Reachable x y := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      show (SimpleGraph.fromRel R).Adj b c
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun e => hirr b (e ▸ hbc), Or.inl hbc⟩
  obtain ⟨w⟩ := hr
  refine ⟨w.bypass.support, w.bypass_isPath.support_nodup, ?_, ?_, ?_⟩
  · exact List.IsChain.imp (fun a b hab => by
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      exacts [h, hsymm _ _ h]) w.bypass.isChain_adj_support
  · rw [List.head?_eq_some_head w.bypass.support_ne_nil, w.bypass.head_support]
  · rw [List.getLast?_eq_some_getLast w.bypass.support_ne_nil, w.bypass.getLast_support]
theorem sym2_of {α : Type*} {a b u v : α} (hne : a ≠ b) (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) :
    s(a, b) = s(u, v) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne
section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
  {P : W → W → List U} (hS : IsSubdivisionVia J H φ P)
include hS
theorem nodupP {u v : W} (huv : J.Adj u v) : (P u v).Nodup := (hS.2.1 u v huv).1.2.1
theorem chainP {u v : W} (huv : J.Adj u v) : (P u v).IsChain H.Adj := (hS.2.1 u v huv).1.2.2
theorem headP {u v : W} (huv : J.Adj u v) : (P u v)[0]? = some (φ u) := by
  rw [← List.head?_eq_getElem?]; exact (hS.2.1 u v huv).2.1
theorem lastP {u v : W} (huv : J.Adj u v) : (P u v)[(P u v).length - 1]? = some (φ v) := by
  rw [← List.getLast?_eq_getElem?]; exact (hS.2.1 u v huv).2.2.1
theorem revP {u v : W} (huv : J.Adj u v) : P v u = (P u v).reverse := (hS.2.1 u v huv).2.2.2.1
theorem lenP {u v : W} (huv : J.Adj u v) : 2 ≤ (P u v).length := by
  have h1 := headP hS huv
  have h2 := lastP hS huv
  by_contra h
  have hne : (P u v).length ≠ 0 := by
    intro h0; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
  rw [show (P u v).length - 1 = 0 by omega, h1] at h2
  exact huv.ne (hS.1 (Option.some_inj.mp h2))
theorem inner_not_range {u v : W} (huv : J.Adj u v) {i : ℕ} (h0 : 0 < i)
    (hi : i + 1 < (P u v).length) : (P u v)[i] ∉ Set.range φ := by
  apply (hS.2.1 u v huv).2.2.2.2
  rw [List.mem_iff_getElem]
  refine ⟨i - 1, by simp; omega, ?_⟩
  simp only [List.getElem_dropLast, List.getElem_tail]
  congr 1; omega
theorem range_of_end {u v : W} (huv : J.Adj u v) {i : ℕ} (hi : i < (P u v).length)
    (h : i = 0 ∨ i + 1 = (P u v).length) :
    (P u v)[i] = φ u ∧ i = 0 ∨ (P u v)[i] = φ v ∧ i + 1 = (P u v).length := by
  rcases h with h | h
  · left; refine ⟨?_, h⟩
    have := headP hS huv
    rw [List.getElem?_eq_getElem (by omega)] at this
    subst h; exact Option.some_inj.mp this
  · right; refine ⟨?_, h⟩
    have := lastP hS huv
    rw [List.getElem?_eq_getElem (by omega)] at this
    have e : (P u v).length - 1 = i := by omega
    simp only [e] at this; exact Option.some_inj.mp this
theorem common_range {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x))
    {z : U} (hz : z ∈ P u v) (hz' : z ∈ P w x) : z ∈ Set.range φ := by
  by_contra hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have h0 : i ≠ 0 := by
    intro h; subst h
    rcases range_of_end hS huv hi (Or.inl rfl) with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hr ⟨_, h.symm⟩
  have h1 : i + 1 ≠ (P u v).length := by
    intro h
    rcases range_of_end hS huv hi (Or.inr h) with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hr ⟨_, h.symm⟩
  apply hS.2.2.1 u v w x huv hwx hne _ _ hz'
  rw [List.mem_iff_getElem]
  refine ⟨i - 1, by simp; omega, ?_⟩
  simp only [List.getElem_dropLast, List.getElem_tail]
  congr 1; omega
theorem phi_mem {u v a : W} (huv : J.Adj u v) (h : φ a ∈ P u v) : a = u ∨ a = v := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  by_cases hend : i = 0 ∨ i + 1 = (P u v).length
  · rcases range_of_end hS huv hi hend with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; exact hS.1 (he.symm.trans h1)
    · right; exact hS.1 (he.symm.trans h1)
  · push Not at hend
    exact absurd ⟨a, he.symm⟩ (inner_not_range hS huv (by omega) (by omega))
theorem edge_track {a b : U} (hab : H.Adj a b) : ∃ w x, J.Adj w x ∧ ∃ (i : ℕ) (h : i + 1 < (P w x).length),
    (P w x)[i] = a ∧ (P w x)[i + 1] = b := by
  obtain ⟨w, x, hwx, hm⟩ := hS.2.2.2.2 a b hab
  obtain ⟨i, hi, he⟩ := (mem_tel _ _).mp hm
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨w, x, hwx, i, hi, h1.symm, h2.symm⟩
  · refine ⟨x, w, hwx.symm, (P w x).length - 2 - i, ?_, ?_, ?_⟩
    · rw [revP hS hwx, List.length_reverse]; omega
    · simp only [revP hS hwx, List.getElem_reverse]; rw [h1]; congr 1; omega
    · simp only [revP hS hwx, List.getElem_reverse]; rw [h2]; congr 1; omega
theorem adj_common {a b : U} (hab : H.Adj a b) : ∃ u v, J.Adj u v ∧ a ∈ P u v ∧ b ∈ P u v := by
  obtain ⟨w, x, hwx, i, hi, ha, hb⟩ := edge_track hS hab
  exact ⟨w, x, hwx, ha ▸ List.getElem_mem _, hb ▸ List.getElem_mem _⟩
theorem adj_consec {u v : W} (huv : J.Adj u v) {a b : U} (hab : H.Adj a b) {i k : ℕ}
    (hi : i < (P u v).length) (hk : k < (P u v).length) (ha : (P u v)[i] = a) (hb : (P u v)[k] = b) :
    i + 1 = k ∨ k + 1 = i := by
  obtain ⟨w, x, hwx, j, hj, ha', hb'⟩ := edge_track hS hab
  have nd := nodupP hS huv
  by_cases hs : s(u, v) = s(w, x)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 : i = j := (List.Nodup.getElem_inj_iff nd).mp (ha.trans ha'.symm)
      have e2 : k = j + 1 := (List.Nodup.getElem_inj_iff nd).mp (hb.trans hb'.symm)
      omega
    · simp only [revP hS huv, List.getElem_reverse, List.length_reverse] at ha' hb' hj
      have e1 : i = (P u v).length - 1 - j := (List.Nodup.getElem_inj_iff nd).mp (ha.trans ha'.symm)
      have e2 : k = (P u v).length - 1 - (j + 1) := (List.Nodup.getElem_inj_iff nd).mp (hb.trans hb'.symm)
      omega
  · exfalso
    obtain ⟨a', rfl⟩ := common_range hS huv hwx hs (ha ▸ List.getElem_mem _) (ha' ▸ List.getElem_mem _)
    obtain ⟨b', rfl⟩ := common_range hS huv hwx hs (hb ▸ List.getElem_mem _) (hb' ▸ List.getElem_mem _)
    have h1 := phi_mem hS huv (ha ▸ List.getElem_mem _)
    have h2 := phi_mem hS hwx (ha' ▸ List.getElem_mem _)
    have h3 := phi_mem hS huv (hb ▸ List.getElem_mem _)
    have h4 := phi_mem hS hwx (hb' ▸ List.getElem_mem _)
    have hne : a' ≠ b' := fun e => hab.ne (by rw [e])
    exact hs ((sym2_of hne h1 h3).symm.trans (sym2_of hne h2 h4))
theorem tracks_same {u v w x : W} (huv : J.Adj u v) (hs : s(u, v) = s(w, x)) (e : Sym2 U) :
    e ∈ trackEdges (P w x) ↔ e ∈ trackEdges (P u v) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · show e ∈ trackEdgeList (P v u) ↔ e ∈ trackEdgeList (P u v)
    rw [revP hS huv, mem_tel_rev]
theorem on_branch (hdeg : ∀ w, ∃ x, J.Adj w x) (z : U) : ∃ u v, J.Adj u v ∧ z ∈ P u v := by
  rcases hS.2.2.2.1 z with ⟨w, rfl⟩ | h
  · obtain ⟨x, hwx⟩ := hdeg w
    refine ⟨w, x, hwx, ?_⟩
    have := headP hS hwx
    exact List.mem_of_getElem? this
  · exact h
end
theorem conn_of_rtg {U : Type*} (H : SimpleGraph U) (z₁ z₂ : U) (x₀ : U) (hx₀ : x₀ ≠ z₁ ∧ x₀ ≠ z₂)
    (h : ∀ x y, x ≠ z₁ ∧ x ≠ z₂ → y ≠ z₁ ∧ y ≠ z₂ →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) x y) :
    (H.induce ({z₁, z₂} : Set U)ᶜ).Connected := by
  have mem : ∀ a, a ∈ ({z₁, z₂} : Set U)ᶜ ↔ a ≠ z₁ ∧ a ≠ z₂ := by
    intro a; simp
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨x₀, (mem x₀).mpr hx₀⟩⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have hr := h a b ((mem a).mp ha) ((mem b).mp hb)
  revert hb
  induction hr with
  | refl => intro _; rfl
  | @tail c d _ hcd ih =>
    intro _
    have hc : c ∈ ({z₁, z₂} : Set U)ᶜ := (mem c).mpr ⟨hcd.2.1, hcd.2.2.1⟩
    exact (ih hc).trans (SimpleGraph.Adj.reachable (show H.Adj c d from hcd.1))
theorem track_join {U : Type*} (H : SimpleGraph U) (q : List U) (hq : q.Nodup) (hc : q.IsChain H.Adj)
    {c₁ c₂ a₁ a₂ : U} (h1 : q.head? = some a₁) (h2 : q.getLast? = some a₂) (n1 : c₁ ∉ q) (n2 : c₂ ∉ q)
    (h12 : c₁ ≠ c₂) (j1 : H.Adj c₁ a₁) (j2 : H.Adj a₂ c₂) :
    IsTrack H (c₁ :: (q ++ [c₂])) := by
  have hl : 0 < q.length := by
    rcases q with _ | ⟨x, q⟩
    · simp at h1
    · simp
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨n1, h12⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hq, List.nodup_singleton _, ?_⟩
    intro a ha b hb e; simp at hb; subst hb; subst e; exact n2 ha
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi : i + 1 < q.length + 2 := by simpa using hi
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at h1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h2
    have h1 := Option.some_inj.mp h1
    have h2 := Option.some_inj.mp h2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [List.getElem_append_left hl, h1]; exact j1
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp only [List.getElem_cons_succ]
      by_cases hk : k + 1 < q.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk]
        exact List.isChain_iff_getElem.mp hc k hk
      · have hk' : k + 1 = q.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        have : q[k] = a₂ := by rw [← h2]; congr 1; omega
        rw [this]; exact j2
end S58hA
open StrongPerfectGraph.LineGraph SPGT
namespace S58hS
theorem rmono {W : Type*} {R S : W → W → Prop} (h : ∀ a b, R a b → S a b) {a b : W}
    (hr : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact ih.tail (h _ _ hcb)
theorem rsymm {W : Type*} {R : W → W → Prop} (hsym : ∀ a b, R a b → R b a) {a b : W}
    (hr : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact Relation.ReflTransGen.head (hsym _ _ hcb) ih
theorem escape {W : Type*} (R : W → W → Prop) (hsym : ∀ a b, R a b → R b a) (good : W → Prop)
    (p : W) (hcore : ∀ a b, good a → good b → a ≠ p → b ≠ p → Relation.ReflTransGen R a b)
    (r : W) (hr : good r) (hrp : r ≠ p) (hpr : R p r) :
    ∀ a b, good a → good b → Relation.ReflTransGen R a b := by
  have reach : ∀ a, good a → ∃ c, good c ∧ c ≠ p ∧ Relation.ReflTransGen R a c := by
    intro a ha
    by_cases hap : a = p
    · subst hap; exact ⟨r, hr, hrp, Relation.ReflTransGen.single hpr⟩
    · exact ⟨a, ha, hap, Relation.ReflTransGen.refl⟩
  intro a b ha hb
  obtain ⟨c, hc, hcp, hac⟩ := reach a ha
  obtain ⟨d, hd, hdp, hbd⟩ := reach b hb
  exact hac.trans ((hcore c d hc hd hcp hdp).trans (rsymm hsym hbd))
section
variable {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
include hJ
theorem conn0 (S : Finset W) (hS : S.card ≤ 2) (a b : W) (ha : a ∉ S) (hb : b ∉ S) :
    Relation.ReflTransGen (fun x y => J.Adj x y ∧ x ∉ S ∧ y ∉ S) a b := by
  have hc := hJ.2 S hS
  have hr := hc.preconnected ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ x y : ((↑S : Set W)ᶜ : Set W),
      Relation.ReflTransGen (J.induce ((↑S : Set W)ᶜ)).Adj x y →
      Relation.ReflTransGen (fun x y => J.Adj x y ∧ x ∉ S ∧ y ∉ S) x.1 y.1 := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      exact ih.tail ⟨hcd, c.2, d.2⟩
  exact key _ _ hr
theorem deg3 (a : W) (E : Finset W) (ha : a ∉ E) (hE : E.card ≤ 2) : ∃ r, J.Adj a r ∧ r ∉ E := by
  by_contra h; push Not at h
  obtain ⟨b, hb⟩ : ∃ b, b ∉ insert a E := by
    by_contra h'; push Not at h'
    have : Fintype.card W ≤ (insert a E).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (fun x _ => h' x)
    have h2 := Finset.card_insert_le a E
    have := hJ.1; omega
  have hb' : b ∉ E := fun h => hb (Finset.mem_insert_of_mem h)
  have hab : a ≠ b := fun e => hb (e ▸ Finset.mem_insert_self a E)
  have hr := conn0 hJ E hE a b ha hb'
  rcases Relation.ReflTransGen.cases_head hr with h0 | ⟨c, hc, -⟩
  · exact hab h0
  · exact hc.2.2 (h c hc.1)
theorem connL1 (w p q : W) (hpq : J.Adj p q) (a b : W) (ha : a ≠ w) (hb : b ≠ w) :
    Relation.ReflTransGen (fun x y => J.Adj x y ∧ x ≠ w ∧ y ≠ w ∧ s(x, y) ≠ s(p, q)) a b := by
  have hcore : ∀ a b, a ≠ w → b ≠ w → a ≠ p → b ≠ p →
      Relation.ReflTransGen (fun x y => J.Adj x y ∧ x ≠ w ∧ y ≠ w ∧ s(x, y) ≠ s(p, q)) a b := by
    intro a b ha hb hap hbp
    have := conn0 hJ {w, p} (Finset.card_le_two) a b (by simp [ha, hap]) (by simp [hb, hbp])
    refine rmono (fun x y h => ?_) this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    refine ⟨h.1, h.2.1.1, h.2.2.1, fun e => ?_⟩
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨-, h2⟩
    exacts [h.2.1.2 h1, h.2.2.2 h2]
  by_cases hpw : p = w
  · subst hpw; exact hcore a b ha hb ha hb
  obtain ⟨r, hpr, hr⟩ := deg3 hJ p {w, q} (by simp [hpw, hpq.ne]) Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  refine escape _ (fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Sym2.eq_swap]; exact h.2.2.2⟩)
    (· ≠ w) p hcore r hr.1 hpr.ne.symm ⟨hpr, hpw, hr.1, fun e => ?_⟩ a b ha hb
  rcases Sym2.eq_iff.mp e with ⟨-, h2⟩ | ⟨h1, -⟩
  exacts [hr.2 h2, hpq.ne h1 |>.elim]
theorem connL2 (p q p' q' : W) (hpq : J.Adj p q) (hpq' : J.Adj p' q') (a b : W) :
    Relation.ReflTransGen (fun x y => J.Adj x y ∧ s(x, y) ≠ s(p, q) ∧ s(x, y) ≠ s(p', q')) a b := by
  have hcore : ∀ a b, True → True → a ≠ p → b ≠ p →
      Relation.ReflTransGen (fun x y => J.Adj x y ∧ s(x, y) ≠ s(p, q) ∧ s(x, y) ≠ s(p', q')) a b := by
    intro a b _ _ hap hbp
    refine rmono (fun x y h => ?_) (connL1 hJ p p' q' hpq' a b hap hbp)
    refine ⟨h.1, fun e => ?_, h.2.2.2⟩
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨-, h2⟩
    exacts [h.2.1 h1, h.2.2.1 h2]
  let x := if p = p' then q' else p'
  have hpx : p ≠ x := by
    simp only [x]; split_ifs with h
    · rw [h]; exact hpq'.ne
    · exact h
  obtain ⟨r, hpr, hr⟩ := deg3 hJ p {q, x} (by simp [hpq.ne, hpx]) Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  refine escape _ (fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1,
    by rw [Sym2.eq_swap]; exact h.2.2⟩) (fun _ => True) p hcore r trivial hpr.ne.symm
    ⟨hpr, fun e => ?_, fun e => ?_⟩ a b trivial trivial
  · rcases Sym2.eq_iff.mp e with ⟨-, h2⟩ | ⟨h1, -⟩
    exacts [hr.1 h2, hpq.ne h1 |>.elim]
  · rcases Sym2.eq_iff.mp e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply hr.2; simp only [x, if_pos h1]; exact h2
    · by_cases hpp : p = p'
      · exact hpq'.ne (hpp.symm.trans h1)
      · apply hr.2; simp only [x, if_neg hpp]; exact h2
end
open S58hA
theorem branch_seg {U : Type*} (H : SimpleGraph U) (z₁ z₂ : U) (l : List U) (hl : l.IsChain H.Adj)
    (i j : ℕ) (hij : i ≤ j) (hj : j < l.length)
    (hok : ∀ m (hm : m < l.length), i ≤ m → m ≤ j → l[m] ≠ z₁ ∧ l[m] ≠ z₂) :
    Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂)
      (l[i]'(by omega)) l[j] := by
  induction j, hij using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ n hin ih =>
    refine (ih (by omega) (fun m hm h1 h2 => hok m hm h1 (by omega))).tail ?_
    have h1 := hok n (by omega) hin (by omega)
    have h2 := hok (n + 1) hj (by omega) le_rfl
    exact ⟨List.isChain_iff_getElem.mp hl n hj, h1.1, h1.2, h2.1, h2.2⟩
section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
  {P : W → W → List U} (hS : IsSubdivisionVia J H φ P)
include hS
theorem end_or_inner {a b : W} (hab : J.Adj a b) {y : U} (hy : y ∈ P a b) :
    y = φ a ∨ y = φ b ∨ y ∉ Set.range φ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  by_cases hend : i = 0 ∨ i + 1 = (P a b).length
  · rcases range_of_end hS hab hi hend with ⟨h, -⟩ | ⟨h, -⟩
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · push Not at hend
    exact Or.inr (Or.inr (inner_not_range hS hab (by omega) (by omega)))
theorem lift_branch (z₁ z₂ : U) {a b : W} (hab : J.Adj a b) (hok : ∀ y ∈ P a b, y ≠ z₁ ∧ y ≠ z₂) :
    Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) (φ a) (φ b) := by
  have hL := lenP hS hab
  have h := branch_seg H z₁ z₂ (P a b) (chainP hS hab) 0 ((P a b).length - 1) (by omega) (by omega)
    (fun m hm _ _ => hok _ (List.getElem_mem _))
  have e0 := headP hS hab
  have e1 := lastP hS hab
  rw [List.getElem?_eq_getElem (by omega)] at e0 e1
  rwa [Option.some_inj.mp e0, Option.some_inj.mp e1] at h
end
section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
  {P : W → W → List U} (hS : IsSubdivisionVia J H φ P)
include hS
theorem reach_or_between (hdeg : ∀ w, ∃ x, J.Adj w x) (z₁ z₂ x : U) (hx : x ≠ z₁ ∧ x ≠ z₂) :
    (∃ a, φ a ≠ z₁ ∧ φ a ≠ z₂ ∧
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) x (φ a)) ∨
    (∃ u v, J.Adj u v ∧ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < (P u v).length ∧
      (P u v)[i]? = some z₁ ∧ (P u v)[k]? = some z₂ ∧ (P u v)[j]? = some x) := by
  obtain ⟨u, v, huv, hxm⟩ := on_branch hS hdeg x
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hxm
  have hL := lenP hS huv
  have nd := nodupP hS huv
  have e0 := headP hS huv
  have e1 := lastP hS huv
  rw [List.getElem?_eq_getElem (by omega)] at e0 e1
  have e0 := Option.some_inj.mp e0
  have e1 := Option.some_inj.mp e1
  by_cases hlow : ∃ i, ∃ hi : i < t, (P u v)[i]'(by omega) = z₁ ∨ (P u v)[i]'(by omega) = z₂
  · by_cases hhigh : ∃ k, ∃ hk : k < (P u v).length, t < k ∧ ((P u v)[k] = z₁ ∨ (P u v)[k] = z₂)
    · right
      obtain ⟨i, hi, hiz⟩ := hlow
      obtain ⟨k, hk, htk, hkz⟩ := hhigh
      have hne : (P u v)[i]'(by omega) ≠ (P u v)[k] := by
        intro h; have := (List.Nodup.getElem_inj_iff nd).mp h; omega
      rcases hiz with hiz | hiz
      · have hkz : (P u v)[k] = z₂ := hkz.resolve_left (fun h => hne (hiz.trans h.symm))
        refine ⟨u, v, huv, i, t, k, hi, htk, hk, ?_, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem (by omega), hiz]
        · rw [List.getElem?_eq_getElem hk, hkz]
        · rw [List.getElem?_eq_getElem ht]
      · have hkz : (P u v)[k] = z₁ := hkz.resolve_right (fun h => hne (hiz.trans h.symm))
        refine ⟨v, u, huv.symm, (P u v).length - 1 - k, (P u v).length - 1 - t,
          (P u v).length - 1 - i, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · rw [revP hS huv, List.length_reverse]; omega
        · rw [revP hS huv, List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)]
          rw [← hkz]; congr 2; omega
        · rw [revP hS huv, List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)]
          rw [← hiz]; congr 2; omega
        · rw [revP hS huv, List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)]
          congr 2; omega
    · left
      push Not at hhigh
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [← e1]
        rcases Nat.lt_or_ge t ((P u v).length - 1) with h | h
        · exact (hhigh _ (by omega) h).1
        · have : (P u v)[(P u v).length - 1] = (P u v)[t] := by congr 1; omega
          rw [this]; exact hx.1
      · rw [← e1]
        rcases Nat.lt_or_ge t ((P u v).length - 1) with h | h
        · exact (hhigh _ (by omega) h).2
        · have : (P u v)[(P u v).length - 1] = (P u v)[t] := by congr 1; omega
          rw [this]; exact hx.2
      · rw [← e1]
        refine S58hS.branch_seg H z₁ z₂ (P u v) (chainP hS huv) t _ (by omega) (by omega) ?_
        intro m hm h1 h2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact hx
        · exact hhigh m hm h
  · left
    push Not at hlow
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [← e0]
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; exact hx.1
      · exact (hlow 0 h).1
    · rw [← e0]
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; exact hx.2
      · exact (hlow 0 h).2
    · rw [← e0]
      refine S58hS.rsymm (fun a b h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩) ?_
      refine S58hS.branch_seg H z₁ z₂ (P u v) (chainP hS huv) 0 t (by omega) ht ?_
      intro m hm h1 h2
      rcases Nat.eq_or_lt_of_le h2 with h | h
      · subst h; exact hx
      · exact hlow m h
end
end S58hS
open S58hA S58hS in
theorem solution {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (z₁ z₂ x y : U) (hx : x ≠ z₁ ∧ x ≠ z₂) (hy : y ≠ z₁ ∧ y ≠ z₂)
    (hxy : ¬ Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) x y) :
    ∃ u v, J.Adj u v ∧ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < (P u v).length ∧
      (P u v)[i]? = some z₁ ∧ (P u v)[k]? = some z₂ ∧
      ((P u v)[j]? = some x ∨ (P u v)[j]? = some y) := by
  classical
  have hdeg : ∀ w, ∃ x, J.Adj w x := fun w => by
    obtain ⟨r, hr, -⟩ := deg3 hJ w ∅ (by simp) (by simp); exact ⟨r, hr⟩
  have hsymz : ∀ a b, (H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) →
      (H.Adj b a ∧ b ≠ z₁ ∧ b ≠ z₂ ∧ a ≠ z₁ ∧ a ≠ z₂) :=
    fun a b h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩
  have step1 : ∀ a b, φ a ≠ z₁ ∧ φ a ≠ z₂ → φ b ≠ z₁ ∧ φ b ≠ z₂ →
      Relation.ReflTransGen (fun a b => J.Adj a b ∧ ∀ y ∈ P a b, y ≠ z₁ ∧ y ≠ z₂) a b := by
    intro a b ha hb
    by_cases hr1 : z₁ ∈ Set.range φ <;> by_cases hr2 : z₂ ∈ Set.range φ
    · obtain ⟨w₁, rfl⟩ := hr1
      obtain ⟨w₂, rfl⟩ := hr2
      refine rmono (fun c d h => ⟨h.1, fun y' hy' => ?_⟩) (conn0 hJ {w₁, w₂} Finset.card_le_two a b
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => ha.1 (e ▸ rfl), fun e => ha.2 (e ▸ rfl)⟩)
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun e => hb.1 (e ▸ rfl), fun e => hb.2 (e ▸ rfl)⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      rcases end_or_inner hS h.1 hy' with rfl | rfl | hn
      · exact ⟨fun e => h.2.1.1 (hS.1 e), fun e => h.2.1.2 (hS.1 e)⟩
      · exact ⟨fun e => h.2.2.1 (hS.1 e), fun e => h.2.2.2 (hS.1 e)⟩
      · exact ⟨fun e => hn ⟨w₁, e.symm⟩, fun e => hn ⟨w₂, e.symm⟩⟩
    · obtain ⟨w₁, rfl⟩ := hr1
      obtain ⟨p, q, hpq, hz⟩ := on_branch hS hdeg z₂
      refine rmono (fun c d h => ⟨h.1, fun y' hy' => ⟨fun e => ?_, fun e => ?_⟩⟩)
        (connL1 hJ w₁ p q hpq a b (fun e => ha.1 (e ▸ rfl)) (fun e => hb.1 (e ▸ rfl)))
      · subst e
        rcases phi_mem hS h.1 hy' with e | e
        exacts [h.2.1 e.symm, h.2.2.1 e.symm]
      · subst e
        exact hr2 (common_range hS h.1 hpq h.2.2.2 hy' hz)
    · obtain ⟨w₂, rfl⟩ := hr2
      obtain ⟨p, q, hpq, hz⟩ := on_branch hS hdeg z₁
      refine rmono (fun c d h => ⟨h.1, fun y' hy' => ⟨fun e => ?_, fun e => ?_⟩⟩)
        (connL1 hJ w₂ p q hpq a b (fun e => ha.2 (e ▸ rfl)) (fun e => hb.2 (e ▸ rfl)))
      · subst e
        exact hr1 (common_range hS h.1 hpq h.2.2.2 hy' hz)
      · subst e
        rcases phi_mem hS h.1 hy' with e | e
        exacts [h.2.1 e.symm, h.2.2.1 e.symm]
    · obtain ⟨p, q, hpq, hz⟩ := on_branch hS hdeg z₁
      obtain ⟨p', q', hpq', hz'⟩ := on_branch hS hdeg z₂
      refine rmono (fun c d h => ⟨h.1, fun y' hy' => ⟨fun e => ?_, fun e => ?_⟩⟩)
        (connL2 hJ p q p' q' hpq hpq' a b)
      · subst e
        exact hr1 (common_range hS h.1 hpq h.2.1 hy' hz)
      · subst e
        exact hr2 (common_range hS h.1 hpq' h.2.2 hy' hz')
  have step2 : ∀ a b, Relation.ReflTransGen (fun a b => J.Adj a b ∧ ∀ y ∈ P a b, y ≠ z₁ ∧ y ≠ z₂) a b →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) (φ a) (φ b) := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hcd ih => exact ih.trans (lift_branch hS z₁ z₂ hcd.1 hcd.2)
  by_contra hcon
  rcases reach_or_between hS hdeg z₁ z₂ x hx with ⟨a, ha1, ha2, hxa⟩ | ⟨u, v, huv, i, j, k, h1, h2, h3, h4, h5, h6⟩
  · rcases reach_or_between hS hdeg z₁ z₂ y hy with ⟨b, hb1, hb2, hyb⟩ | ⟨u, v, huv, i, j, k, h1, h2, h3, h4, h5, h6⟩
    · exact hxy (hxa.trans ((step2 a b (step1 a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩)).trans (rsymm hsymz hyb)))
    · exact hcon ⟨u, v, huv, i, j, k, h1, h2, h3, h4, h5, Or.inr h6⟩
  · exact hcon ⟨u, v, huv, i, j, k, h1, h2, h3, h4, h5, Or.inl h6⟩
