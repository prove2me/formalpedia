-- Prove2me | solution 1 for SPGT.S58.lemma_5_7_abs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:01.730942+00:00
-- url     : https://prove2.me/submissions/131717e9-fc89-4aa5-a361-cb8512c638bd

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision
import Theorems.hex_8a.hex_fc.Thm_SPGT_S58_lemma_5_5
import Theorems.hex_99.hex_b6.Thm_SPGT_S58_lemma_5_6
import Theorems.hex_4c.hex_95.Thm_SPGT_S58_subdiv_sep
import Theorems.hex_5b.hex_10.Thm_SPGT_S58_lemma_5_7_claim2
import Theorems.hex_ea.hex_c5.Thm_SPGT_S58_lemma_5_7_claim4
import Theorems.hex_72.hex_16.Thm_SPGT_S58_bip_cover2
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
namespace S58hA
theorem star {U : Type*} (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hdis : ¬ ∃ e₁ ∈ X, ∃ e₂ ∈ X, ∀ z, z ∈ e₁ → z ∉ e₂) (d : U) : ∃ c, ∀ e ∈ X, c ∈ e := by
  by_cases hX0 : X = ∅
  · exact ⟨d, by simp [hX0]⟩
  obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hX0
  induction e₀ using Sym2.ind with
  | _ a b =>
  have hab : H.Adj a b := hX he₀
  have meet : ∀ e ∈ X, ∀ e' ∈ X, ∃ z, z ∈ e ∧ z ∈ e' := by
    intro e he e' he'
    by_contra h; push Not at h
    exact hdis ⟨e, he, e', he', h⟩
  by_cases ha : ∀ e ∈ X, a ∈ e
  · exact ⟨a, ha⟩
  by_cases hb : ∀ e ∈ X, b ∈ e
  · exact ⟨b, hb⟩
  exfalso
  push Not at ha hb
  obtain ⟨e₁, he₁, ha₁⟩ := ha
  obtain ⟨e₂, he₂, hb₂⟩ := hb
  have hb1 : b ∈ e₁ := by
    obtain ⟨z, hz, hz'⟩ := meet _ he₀ _ he₁
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact absurd hz' ha₁
    · exact hz'
  have ha2 : a ∈ e₂ := by
    obtain ⟨z, hz, hz'⟩ := meet _ he₀ _ he₂
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hz'
    · exact absurd hz' hb₂
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.mp hb1
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp ha2
  have h1 : H.Adj b q := hX he₁
  have h2 : H.Adj a t := hX he₂
  obtain ⟨z, hz, hz'⟩ := meet _ he₁ _ he₂
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rcases Sym2.mem_iff.mp hz' with h | h
  · exact hab.ne h.symm
  · exact hb₂ (h ▸ Sym2.mem_mk_right _ _)
  · exact ha₁ (h ▸ Sym2.mem_mk_right _ _)
  · subst h
    exact zmod2_three (hcol _ _ hab) (hcol _ _ h1) (hcol _ _ h2)
theorem claim1 {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
    {P : W → W → List U} (hS : IsSubdivisionVia J H φ P) (hdeg : ∀ w, ∃ x, J.Adj w x)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet) (c : U) (hc : ∀ e ∈ X, c ∈ e) :
    (∃ b, X ⊆ H.incidenceSet (φ b)) ∨ (∃ u v, J.Adj u v ∧ X ⊆ trackEdges (P u v)) := by
  by_cases hr : c ∈ Set.range φ
  · obtain ⟨b, rfl⟩ := hr
    exact Or.inl ⟨b, fun e he => ⟨hX he, hc e he⟩⟩
  obtain ⟨u, v, huv, hcm⟩ := on_branch hS hdeg c
  refine Or.inr ⟨u, v, huv, fun e he => ?_⟩
  obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp (hc e he)
  have hadj : H.Adj c d := hX he
  obtain ⟨w, x, hwx, hm⟩ := hS.2.2.2.2 c d hadj
  have hcw : c ∈ P w x := by
    obtain ⟨i, hi, he'⟩ := (mem_tel _ _).mp hm
    have : c ∈ s((P w x)[i], (P w x)[i + 1]) := he' ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp this with h | h <;> rw [h] <;> exact List.getElem_mem _
  by_cases hs : s(u, v) = s(w, x)
  · exact (tracks_same hS huv hs _).mp hm
  · exact absurd (common_range hS huv hwx hs hcm hcw) hr
theorem no56 {U : Type*} [DecidableEq U] (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {c c' : U} (hXc : ∀ e ∈ X, c ∈ e ∨ c' ∈ e) (hcc : col c ≠ col c') (hnadj : ¬ H.Adj c c')
    (p : List U) (hp : IsTrack H p) {a b x : U} (h0 : p.head? = some a) (ha : s(c, a) ∈ X)
    (h1 : p[1]? = some c) (h2 : p[2]? = some b) (hb : s(c, b) ∉ X) (hl : p.getLast? = some c')
    (hx : p[p.length - 2]? = some x) (hxX : s(c', x) ∈ X) : False := by
  obtain ⟨-, hnd, hch⟩ := hp
  have hlen : 2 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h0
  rw [List.getElem?_eq_getElem (by omega)] at h1 h2
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
  rw [List.getElem?_eq_getElem (by omega)] at hx
  have e0 := Option.some_inj.mp h0
  have e1 := Option.some_inj.mp h1
  have e2 := Option.some_inj.mp h2
  have el := Option.some_inj.mp hl
  have ex := Option.some_inj.mp hx
  have hch' := List.isChain_iff_getElem.mp hch
  have hcb : H.Adj c b := by have := hch' 1 (by omega); rwa [e1, e2] at this
  have hne3 : p.length - 1 ≠ 2 := by
    intro h
    have : p[p.length - 1] = p[2] := by congr 1
    rw [el, e2] at this; subst this; exact hnadj hcb
  have hcolp := col_chain H col hcol p hch (p.length - 1) (by omega)
  have hac : col c = col a + 1 := by
    have := hcol _ _ (hch' 0 (by omega)); rw [e0, e1] at this; exact zmod2_ne this
  rw [el, e0, zmod2_ne hcc, hac] at hcolp
  have hev : Even (p.length - 1) := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    have : ((p.length - 1 : ℕ) : ZMod 2) = 1 + 1 := by linear_combination -hcolp
    rw [this]; rfl
  have h4 : 4 ≤ p.length - 1 := by
    obtain ⟨k, hk⟩ := hev; omega
  obtain ⟨h, hh, hhX⟩ := hno p ⟨by intro h; simp [h] at hlen, hnd, hch⟩ hev h4 _ _
    (tel_head p (by omega)) (tel_last p (by omega))
    (by rw [e0, e1, Sym2.eq_swap]; exact ha)
    (by rw [ex, el, Sym2.eq_swap]; exact hxX)
  obtain ⟨i, hi, hi0, rfl⟩ := (mem_tel_inner _ _).mp hh
  have inj := fun (j k : ℕ) (hj : j < p.length) (hk : k < p.length) =>
    (List.Nodup.getElem_inj_iff hnd (i := j) (hi := hj) (j := k) (hj := hk))
  rcases hXc _ hhX with hc | hc <;> rcases Sym2.mem_iff.mp hc with hc | hc
  · rw [← e1, inj] at hc; subst hc; rw [e1, e2] at hhX; exact hb hhX
  · rw [← e1, inj] at hc; omega
  · rw [← el, inj] at hc; omega
  · rw [← el, inj] at hc; omega
theorem join_odd {U : Type*} [DecidableEq U] (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {c₁ c₂ a₁ a₂ : U} (hXc : ∀ e ∈ X, c₁ ∈ e ∨ c₂ ∈ e) (q : List U) (hqn : q.Nodup)
    (hqc : q.IsChain H.Adj) (hq1 : q.head? = some a₁) (hq2 : q.getLast? = some a₂)
    (hqv : ∀ z ∈ q, z ≠ c₁ ∧ z ≠ c₂) (hc12 : c₁ ≠ c₂) (j1 : H.Adj c₁ a₁) (j2 : H.Adj a₂ c₂)
    (hx1 : s(c₁, a₁) ∈ X) (hx2 : s(c₂, a₂) ∈ X) (ha12 : a₁ ≠ a₂) : col c₁ ≠ col c₂ := by
  have hT := track_join H q hqn hqc hq1 hq2 (fun h => (hqv _ h).1 rfl) (fun h => (hqv _ h).2 rfl)
    hc12 j1 j2
  set T := c₁ :: (q ++ [c₂]) with hTdef
  have hlen : T.length = q.length + 2 := by simp [T]
  have hq0 : 0 < q.length := by
    rcases q with _ | ⟨x, q⟩
    · simp at hq1
    · simp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq0] at hq1
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hq2
  have hqa1 := Option.some_inj.mp hq1
  have hqa2 := Option.some_inj.mp hq2
  have hq2l : 2 ≤ q.length := by
    by_contra h
    apply ha12; rw [← hqa1, ← hqa2]; congr 1; omega
  have g0 : T[0]'(by omega) = c₁ := rfl
  have gi : ∀ i (hi : i < q.length), T[i + 1]'(by omega) = q[i] := by
    intro i hi; simp [T, List.getElem_append_left hi]
  have gl : T[q.length + 1]'(by omega) = c₂ := by simp [T]
  intro hceq
  have hcp := col_chain H col hcol T hT.2.2 (q.length + 1) (by omega)
  rw [gl, g0, hceq] at hcp
  have hev : Even (T.length - 1) := by
    rw [hlen, show q.length + 2 - 1 = q.length + 1 by omega, ← ZMod.natCast_eq_zero_iff_even]
    linear_combination -hcp
  have h4 : 4 ≤ T.length - 1 := by
    rw [hlen] at hev ⊢; obtain ⟨k, hk⟩ := hev; omega
  obtain ⟨h, hh, hhX⟩ := hno T hT hev h4 s(c₁, a₁) s(a₂, c₂)
    (by rw [tel_head T (by omega), g0, gi 0 hq0, hqa1])
    (by
      rw [tel_last T (by omega)]
      have e1 : T[T.length - 2]'(by omega) = T[(q.length - 1) + 1]'(by omega) := by
        congr 1; omega
      have e2 : T[T.length - 1]'(by omega) = T[q.length + 1]'(by omega) := by
        congr 1; omega
      rw [e1, e2, gi _ (by omega), gl, hqa2])
    hx1 (by rw [Sym2.eq_swap]; exact hx2)
  obtain ⟨i, hi, hi0, rfl⟩ := (mem_tel_inner _ _).mp hh
  have m1 : T[i] ∈ q := by
    have : T[i] = T[(i - 1) + 1]'(by omega) := by congr 1; omega
    rw [this, gi _ (by omega)]; exact List.getElem_mem _
  have m2 : T[i + 1] ∈ q := by
    rw [gi _ (by omega)]; exact List.getElem_mem _
  rcases hXc _ hhX with hc | hc <;> rcases Sym2.mem_iff.mp hc with hc | hc
  · exact (hqv _ m1).1 hc.symm
  · exact (hqv _ m2).1 hc.symm
  · exact (hqv _ m1).2 hc.symm
  · exact (hqv _ m2).2 hc.symm
theorem three_in_branch {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
    {P : W → W → List U} (hS : IsSubdivisionVia J H φ P) {u v w : W} (huv : J.Adj u v)
    {n₁ n₂ : U} (h0 : φ w ∈ P u v) (h1 : n₁ ∈ P u v) (h2 : n₂ ∈ P u v)
    (j1 : H.Adj (φ w) n₁) (j2 : H.Adj (φ w) n₂) (hn : n₁ ≠ n₂) : False := by
  obtain ⟨i0, hi0, e0⟩ := List.mem_iff_getElem.mp h0
  obtain ⟨i1, hi1, e1⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨i2, hi2, e2⟩ := List.mem_iff_getElem.mp h2
  have c1 := adj_consec hS huv j1 hi0 hi1 e0 e1
  have c2 := adj_consec hS huv j2 hi0 hi2 e0 e2
  have h12 : i1 ≠ i2 := by
    intro h; subst h; exact hn (e1.symm.trans e2)
  apply inner_not_range hS huv (i := i0) (by omega) (by omega)
  exact ⟨w, e0.symm⟩
theorem fin_two {U : Type*} [DecidableEq U] (C : Finset U) (hC : C.card ≤ 2) (d : U) :
    ∃ c₁ c₂ : U, ∀ c ∈ C, c = c₁ ∨ c = c₂ := by
  by_cases h0 : C = ∅
  · exact ⟨d, d, by simp [h0]⟩
  obtain ⟨c₁, hc₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  by_cases h1 : C.erase c₁ = ∅
  · refine ⟨c₁, c₁, fun c hc => Or.inl ?_⟩
    by_contra hne
    have : c ∈ C.erase c₁ := Finset.mem_erase.mpr ⟨hne, hc⟩
    simp [h1] at this
  obtain ⟨c₂, hc₂⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  refine ⟨c₁, c₂, fun c hc => ?_⟩
  by_contra hne; push Not at hne
  have h21 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂).1
  have hsub : ({c₁, c₂, c} : Finset U) ⊆ C := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hc₁, (Finset.mem_erase.mp hc₂).2, hc]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp; exact ⟨h21.symm, hne.1.symm⟩),
    Finset.card_pair (Ne.symm hne.2)] at this
  omega
end S58hA
open S58hA in
theorem solution {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X) :
    (∀ w, (H.incidenceSet (φ w) \ X).Subsingleton) ∨
    (∃ b, X ⊆ H.incidenceSet (φ b)) ∨
    (∃ u v, J.Adj u v ∧ X ⊆ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ X \ trackEdges (P u v) = H.incidenceSet (φ u) \ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ Odd ((P u v).length - 1) ∧
      X \ trackEdges (P u v) = (H.incidenceSet (φ u) ∪ H.incidenceSet (φ v)) \ trackEdges (P u v)) ∨
    (∃ c₁ c₂, col c₁ ≠ col c₂ ∧ ¬ (∃ u v, J.Adj u v ∧ c₁ ∈ P u v ∧ c₂ ∈ P u v) ∧
      X = H.incidenceSet c₁ ∪ H.incidenceSet c₂) := by
  classical
  have hreachJ : ∀ u v : W, J.Reachable u v := by
    intro u v
    have hc := hJ.2 ∅ (by simp)
    exact (hc.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩).map (SimpleGraph.Embedding.induce _).toHom
  have hdeg : ∀ w, ∃ x, J.Adj w x := by
    intro w
    obtain ⟨y, hy⟩ : ∃ y, y ≠ w := by
      by_contra h; push Not at h
      have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      have := hJ.1; omega
    obtain ⟨p⟩ := hreachJ w y
    cases p with
    | nil => exact absurd rfl hy
    | cons h _ => exact ⟨_, h⟩
  by_cases hsat : ∀ w, (H.incidenceSet (φ w) \ X).Subsingleton
  · exact Or.inl hsat
  push Not at hsat
  obtain ⟨w, hw⟩ := hsat
  obtain ⟨e, he, e', he', hee⟩ := hw
  obtain ⟨n₁, rfl⟩ := Sym2.mem_iff_exists.mp he.1.2
  obtain ⟨n₂, rfl⟩ := Sym2.mem_iff_exists.mp he'.1.2
  have hn₁ : H.Adj (φ w) n₁ := he.1.1
  have hn₂ : H.Adj (φ w) n₂ := he'.1.1
  have hn12 : n₁ ≠ n₂ := fun h => hee (by rw [h])
  by_cases hdis : ∃ e₁ ∈ X, ∃ e₂ ∈ X, ∀ z, z ∈ e₁ → z ∉ e₂
  swap
  · obtain ⟨c, hc⟩ := star H col hcol X hX hdis (φ w)
    rcases claim1 hS hdeg X hX c hc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  let Rx : U → U → Prop := fun a b => H.Adj a b ∧ s(a, b) ∉ X
  let K : Set U := {z | Relation.ReflTransGen Rx (φ w) z}
  have hK0 : φ w ∈ K := Relation.ReflTransGen.refl
  have hK1 : n₁ ∈ K := Relation.ReflTransGen.single ⟨hn₁, he.2⟩
  have hK2 : n₂ ∈ K := Relation.ReflTransGen.single ⟨hn₂, he'.2⟩
  have hKstep : ∀ a b, a ∈ K → H.Adj a b → s(a, b) ∉ X → b ∈ K :=
    fun a b ha hab hx => Relation.ReflTransGen.tail ha ⟨hab, hx⟩
  have hw1 : φ w ≠ n₁ := hn₁.ne
  have hw2 : φ w ≠ n₂ := hn₂.ne
  have three : ∀ c₁ c₂ : U, ∃ z ∈ K, z ≠ c₁ ∧ z ≠ c₂ := by
    intro c₁ c₂
    by_contra h; push Not at h
    have h0 := h _ hK0; have h1 := h _ hK1; have h2 := h _ hK2
    by_cases a0 : φ w = c₁ <;> by_cases a1 : n₁ = c₁ <;> by_cases a2 : n₂ = c₁
    all_goals first
      | exact hw1 (a0.trans a1.symm) | exact hw2 (a0.trans a2.symm) | exact hn12 (a1.trans a2.symm)
      | exact hw1 ((h0 a0).trans (h1 a1).symm) | exact hw2 ((h0 a0).trans (h2 a2).symm)
      | exact hn12 ((h1 a1).trans (h2 a2).symm)
  let Y : Set (Sym2 U) := {e | e ∈ X ∧ ∃ z ∈ e, z ∈ K}
  have hY3 : ¬ ∃ e₁ e₂ e₃ : Sym2 U, e₁ ∈ Y ∧ e₂ ∈ Y ∧ e₃ ∈ Y ∧
      (∀ z, z ∈ e₁ → z ∉ e₂) ∧ (∀ z, z ∈ e₁ → z ∉ e₃) ∧ (∀ z, z ∈ e₂ → z ∉ e₃) := by
    rintro ⟨e₁, e₂, e₃, h1, h2, h3, d12, d13, d23⟩
    exact SPGT.S58.lemma_5_7_claim4 J hJ H φ P hS col hcol X hX hno (φ w)
      ⟨e₁, e₂, e₃, h1.1, h2.1, h3.1, d12, d13, d23, h1.2, h2.2, h3.2⟩
  obtain ⟨C, hC2, hCY⟩ := SPGT.S58.bip_cover2 H col hcol Y (fun e he => hX he.1) hY3
  obtain ⟨c₁, c₂, hc12C⟩ := fin_two C hC2 (φ w)
  have hYc : ∀ e ∈ X, (∃ z ∈ e, z ∈ K) → c₁ ∈ e ∨ c₂ ∈ e := by
    intro e he hz
    obtain ⟨c, hc, hce⟩ := hCY e ⟨he, hz⟩
    rcases hc12C c hc with rfl | rfl
    exacts [Or.inl hce, Or.inr hce]
  let C' : Set U := K ∪ {c₁, c₂}
  let D' : Set U := Kᶜ ∪ {c₁, c₂}
  have hCD : C' ∪ D' = Set.univ := by
    ext z; by_cases hz : z ∈ K <;> simp [C', D', hz]
  have hE : ∀ a b, H.Adj a b → (a ∈ C' ∧ b ∈ C') ∨ (a ∈ D' ∧ b ∈ D') := by
    have key : ∀ a b, H.Adj a b → a ∈ K → b ∉ K → (a ∈ C' ∧ b ∈ C') ∨ (a ∈ D' ∧ b ∈ D') := by
      intro a b hab ha hb
      have hx : s(a, b) ∈ X := by by_contra hx; exact hb (hKstep a b ha hab hx)
      rcases hYc _ hx ⟨a, Sym2.mem_mk_left _ _, ha⟩ with h | h <;> rcases Sym2.mem_iff.mp h with h | h
      · right; exact ⟨Or.inr (by simp [h]), Or.inl hb⟩
      · left; exact ⟨Or.inl ha, Or.inr (by simp [h])⟩
      · right; exact ⟨Or.inr (by simp [h]), Or.inl hb⟩
      · left; exact ⟨Or.inl ha, Or.inr (by simp [h])⟩
    intro a b hab
    by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
    · left; exact ⟨Or.inl ha, Or.inl hb⟩
    · exact key a b hab ha hb
    · rcases key b a hab.symm hb ha with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
    · right; exact ⟨Or.inl ha, Or.inl hb⟩
  have hI : (C' ∩ D').ncard ≤ 2 := by
    have hsub : C' ∩ D' ⊆ {c₁, c₂} := by
      rintro z ⟨h1 | h1, h2 | h2⟩
      · exact absurd h1 h2
      · exact h2
      · exact h1
      · exact h1
    calc (C' ∩ D').ncard ≤ ({c₁, c₂} : Set U).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({c₂} : Set U).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]
  have hD : D' ≠ Set.univ := by
    obtain ⟨z, hzK, hz1, hz2⟩ := three c₁ c₂
    intro h
    have : z ∈ D' := h ▸ Set.mem_univ z
    rcases this with h | h
    · exact h hzK
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      exacts [hz1 h, hz2 h]
  by_cases hCu : C' = Set.univ
  swap
  · obtain ⟨u, v, huv, hsub | hsub⟩ := SPGT.S58.lemma_5_5 J hJ H φ P hS C' D' hCD hE hI hCu hD
    · exact (three_in_branch hS huv (hsub (Or.inl hK0)) (hsub (Or.inl hK1)) (hsub (Or.inl hK2))
        hn₁ hn₂ hn12).elim
    · refine SPGT.S58.lemma_5_7_claim2 J hJ H φ P hS col hcol X hX hno ⟨u, v, huv, fun e he => ?_⟩
      by_cases hz : ∃ z ∈ e, z ∈ K
      · rcases hYc e he hz with h | h
        · exact ⟨c₁, h, hsub (Or.inr (by simp))⟩
        · exact ⟨c₂, h, hsub (Or.inr (by simp))⟩
      · push Not at hz
        obtain ⟨a, ha⟩ : ∃ a, a ∈ e := Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) e
        exact ⟨a, ha, hsub (Or.inl (hz a ha))⟩
  have hall : ∀ z, z ∈ K ∨ z = c₁ ∨ z = c₂ := by
    intro z
    have : z ∈ C' := hCu ▸ Set.mem_univ z
    rcases this with h | h
    · exact Or.inl h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      exact Or.inr h
  have hXc : ∀ e ∈ X, c₁ ∈ e ∨ c₂ ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
    by_cases ha : a ∈ K
    · exact hYc _ he ⟨a, Sym2.mem_mk_left _ _, ha⟩
    by_cases hb : b ∈ K
    · exact hYc _ he ⟨b, Sym2.mem_mk_right _ _, hb⟩
    rcases (hall a).resolve_left ha with h | h
    · left; rw [h]; exact Sym2.mem_mk_left _ _
    · right; rw [h]; exact Sym2.mem_mk_left _ _
  by_cases hsame : ∃ u v, J.Adj u v ∧ c₁ ∈ P u v ∧ c₂ ∈ P u v
  · obtain ⟨u, v, huv, h1, h2⟩ := hsame
    exact SPGT.S58.lemma_5_7_claim2 J hJ H φ P hS col hcol X hX hno
      ⟨u, v, huv, fun e he => (hXc e he).elim (fun h => ⟨c₁, h, h1⟩) (fun h => ⟨c₂, h, h2⟩)⟩
  have hc12 : c₁ ≠ c₂ := by
    intro h; subst h
    obtain ⟨u, v, huv, hm⟩ := on_branch hS hdeg c₁
    exact hsame ⟨u, v, huv, hm, hm⟩
  have hnadj : ¬ H.Adj c₁ c₂ := fun h => hsame (adj_common hS h)
  have hconn12 : ∀ x y, x ≠ c₁ ∧ x ≠ c₂ → y ≠ c₁ ∧ y ≠ c₂ →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ c₁ ∧ a ≠ c₂ ∧ b ≠ c₁ ∧ b ≠ c₂) x y := by
    intro x y hx hy
    by_contra hxy
    obtain ⟨u, v, huv, i, j, k, -, -, -, hi, hk, -⟩ :=
      SPGT.S58.subdiv_sep J hJ H φ P hS c₁ c₂ x y hx hy hxy
    exact hsame ⟨u, v, huv, List.mem_of_getElem? hi, List.mem_of_getElem? hk⟩
  obtain ⟨a₁, a₂, ha₁X, ha₂X, ha12, ha1c2, ha2c1⟩ : ∃ a₁ a₂, s(c₁, a₁) ∈ X ∧ s(c₂, a₂) ∈ X ∧
      a₁ ≠ a₂ ∧ a₁ ≠ c₂ ∧ a₂ ≠ c₁ := by
    obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hdis
    have key : ∀ e₁ ∈ X, ∀ e₂ ∈ X, (∀ z, z ∈ e₁ → z ∉ e₂) → c₁ ∈ e₁ → c₂ ∈ e₂ →
        ∃ a₁ a₂, s(c₁, a₁) ∈ X ∧ s(c₂, a₂) ∈ X ∧ a₁ ≠ a₂ ∧ a₁ ≠ c₂ ∧ a₂ ≠ c₁ := by
      intro e₁ he₁ e₂ he₂ hd h1 h2
      obtain ⟨a₁, rfl⟩ := Sym2.mem_iff_exists.mp h1
      obtain ⟨a₂, rfl⟩ := Sym2.mem_iff_exists.mp h2
      refine ⟨a₁, a₂, he₁, he₂, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact hd a₁ (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)
      · exact hd c₂ (by rw [h]; exact Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
      · exact hd c₁ (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)
    rcases hXc e₁ he₁ with h1 | h1 <;> rcases hXc e₂ he₂ with h2 | h2
    · exact absurd h2 (hd c₁ h1)
    · exact key e₁ he₁ e₂ he₂ hd h1 h2
    · exact key e₂ he₂ e₁ he₁ (fun z hz hz' => hd z hz' hz) h2 h1
    · exact absurd h2 (hd c₂ h1)
  have hadj1 : H.Adj c₁ a₁ := hX ha₁X
  have hadj2 : H.Adj c₂ a₂ := hX ha₂X
  have hcolc : col c₁ ≠ col c₂ := by
    have hr := hconn12 a₁ a₂ ⟨hadj1.ne.symm, ha1c2⟩ ⟨ha2c1, hadj2.ne.symm⟩
    obtain ⟨q, hqn, hqc, hq1, hq2⟩ := rtg_track _
      (fun a b h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩) (fun a h => h.1.ne rfl) hr
    have hqv : ∀ z ∈ q, z ≠ c₁ ∧ z ≠ c₂ := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      by_cases hi' : i + 1 < q.length
      · have := List.isChain_iff_getElem.mp hqc i hi'
        exact ⟨this.2.1, this.2.2.1⟩
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hq2
        have : q[i] = a₂ := by rw [← Option.some_inj.mp hq2]; congr 1; omega
        rw [this]; exact ⟨ha2c1, hadj2.ne.symm⟩
    exact join_odd H col hcol X hno hXc q hqn (hqc.imp (fun a b h => h.1)) hq1 hq2 hqv hc12
      hadj1 hadj2.symm ha₁X ha₂X ha12
  let A₁ : Set U := {x | H.Adj c₁ x ∧ s(c₁, x) ∈ X}
  let B₁ : Set U := {x | H.Adj c₁ x ∧ s(c₁, x) ∉ X}
  let A₂ : Set U := {x | H.Adj c₂ x ∧ s(c₂, x) ∈ X}
  let B₂ : Set U := {x | H.Adj c₂ x ∧ s(c₂, x) ∉ X}
  by_cases hBn : B₁.Nonempty ∨ B₂.Nonempty
  · exfalso
    have hconn : (H.induce ({c₁, c₂} : Set U)ᶜ).Connected := by
      obtain ⟨z, -, hz1, hz2⟩ := three c₁ c₂
      exact conn_of_rtg H c₁ c₂ z ⟨hz1, hz2⟩ hconn12
    have hloc : ∀ c a, H.Adj c a → (H.induce ({c, a} : Set U)ᶜ).Connected := by
      intro c a hca
      obtain ⟨z, -, hz1, hz2⟩ := three c a
      refine conn_of_rtg H c a z ⟨hz1, hz2⟩ (fun x y hx hy => ?_)
      by_contra hxy
      obtain ⟨u, v, huv, i, j, k, hij, hjk, hk, hi, hk', -⟩ :=
        SPGT.S58.subdiv_sep J hJ H φ P hS c a x y hx hy hxy
      rw [List.getElem?_eq_some_iff] at hi hk'
      obtain ⟨hi1, hi2⟩ := hi
      obtain ⟨hk1, hk2⟩ := hk'
      rcases adj_consec hS huv hca hi1 hk1 hi2 hk2 with h | h <;> omega
    have hcov : ¬ ∃ z : U, (∀ a ∈ A₁, z = c₁ ∨ z = a) ∧ (∀ a ∈ A₂, z = c₂ ∨ z = a) := by
      rintro ⟨z, hz1, hz2⟩
      rcases hz1 a₁ ⟨hadj1, ha₁X⟩ with h1 | h1 <;> rcases hz2 a₂ ⟨hadj2, ha₂X⟩ with h2 | h2
      · exact hc12 (h1.symm.trans h2)
      · exact ha2c1 (h2.symm.trans h1)
      · exact ha1c2 (h1.symm.trans h2)
      · exact ha12 (h1.symm.trans h2)
    have hXc' : ∀ e ∈ X, c₂ ∈ e ∨ c₁ ∈ e := fun e he => (hXc e he).symm
    rcases SPGT.S58.lemma_5_6 H c₁ c₂ hc12 hnadj hconn A₁ B₁ A₂ B₂
      (fun x => ⟨fun h => (em (s(c₁, x) ∈ X)).elim (fun hx => Or.inl ⟨h, hx⟩) (fun hx => Or.inr ⟨h, hx⟩),
        fun h => h.elim (·.1) (·.1)⟩)
      (Set.disjoint_left.mpr (fun x h1 h2 => h2.2 h1.2))
      (fun x => ⟨fun h => (em (s(c₂, x) ∈ X)).elim (fun hx => Or.inl ⟨h, hx⟩) (fun hx => Or.inr ⟨h, hx⟩),
        fun h => h.elim (·.1) (·.1)⟩)
      (Set.disjoint_left.mpr (fun x h1 h2 => h2.2 h1.2))
      ⟨a₁, hadj1, ha₁X⟩ ⟨a₂, hadj2, ha₂X⟩ hBn
      (fun a ha => hloc c₁ a ha.1) (fun a ha => hloc c₂ a ha.1) hcov with
      ⟨p, hp, a, b, x, h0, ha, h1, h2, hb, hl, hx, hxA⟩ | ⟨p, hp, a, b, x, h0, ha, h1, h2, hb, hl, hx, hxA⟩
    · exact no56 H col hcol X hno hXc hcolc hnadj p hp h0 ha.2 h1 h2 hb.2 hl hx hxA.2
    · exact no56 H col hcol X hno hXc' (Ne.symm hcolc) (fun h => hnadj h.symm) p hp h0 ha.2 h1 h2
        hb.2 hl hx hxA.2
  · push Not at hBn
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c₁, c₂, hcolc, hsame, ?_⟩))))
    ext e
    constructor
    · intro he
      rcases hXc e he with h | h
      exacts [Or.inl ⟨hX he, h⟩, Or.inr ⟨hX he, h⟩]
    · rintro (⟨he, h⟩ | ⟨he, h⟩)
      · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h
        by_contra hy
        have : y ∈ B₁ := ⟨he, hy⟩
        rw [hBn.1] at this; exact this
      · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h
        by_contra hy
        have : y ∈ B₂ := ⟨he, hy⟩
        rw [hBn.2] at this; exact this
