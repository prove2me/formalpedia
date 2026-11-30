-- Prove2me | solution 1 for SPGT.S58.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:45.73619+00:00
-- url     : https://prove2.me/submissions/26d2f99f-63bc-46e5-8b54-c18eeca0773f

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision
import Definitions.hex_b2.hex_63.Def_StrongPerfectGraph_LineGraph_IsTrack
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
open StrongPerfectGraph.LineGraph
namespace S58h56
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
theorem restrict_bwd {W : Type*} {R : W → W → Prop} (P : W → Prop) (hR : ∀ u v, R u v → P u)
    {s t : W} (ht : P t) (h : Relation.ReflTransGen R s t) :
    Relation.ReflTransGen (fun u v => R u v ∧ P u ∧ P v) s t ∧ P s := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, ht⟩
  | @tail b c _ hbc ih =>
    obtain ⟨h1, h2⟩ := ih (hR _ _ hbc)
    exact ⟨h1.tail ⟨hbc, hR _ _ hbc, ht⟩, h2⟩
theorem restrict_fwd {W : Type*} {R : W → W → Prop} (P : W → Prop) (hR : ∀ u v, R u v → P u → P v)
    {s t : W} (hs : P s) (h : Relation.ReflTransGen R s t) :
    Relation.ReflTransGen (fun u v => R u v ∧ P u ∧ P v) s t ∧ P t := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hs⟩
  | @tail b c _ hbc ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨h1.tail ⟨hbc, h2, hR _ _ hbc h2⟩, hR _ _ hbc h2⟩
theorem first_hit {W : Type*} {R : W → W → Prop} (T : W → Prop) {s t : W} (hs : ¬ T s)
    (h : Relation.ReflTransGen R s t) (ht : T t) :
    ∃ m t', Relation.ReflTransGen (fun u v => R u v ∧ ¬ T u ∧ ¬ T v) s m ∧ R m t' ∧ T t' ∧ ¬ T m := by
  have key : ∀ t, Relation.ReflTransGen R s t →
      (Relation.ReflTransGen (fun u v => R u v ∧ ¬ T u ∧ ¬ T v) s t ∧ ¬ T t) ∨
      ∃ m t', Relation.ReflTransGen (fun u v => R u v ∧ ¬ T u ∧ ¬ T v) s m ∧ R m t' ∧ T t' ∧ ¬ T m := by
    intro t h
    induction h with
    | refl => exact Or.inl ⟨Relation.ReflTransGen.refl, hs⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨h1, h2⟩ | h
      · by_cases hc : T c
        · exact Or.inr ⟨b, c, h1, hbc, hc, h2⟩
        · exact Or.inl ⟨h1.tail ⟨hbc, h2, hc⟩, hc⟩
      · exact Or.inr h
  rcases key t h with ⟨-, h2⟩ | h
  · exact absurd ht h2
  · exact h
theorem mk_track {U : Type*} [DecidableEq U] (H : SimpleGraph U) {a c b x c' : U}
    (hr : Relation.ReflTransGen (fun u v => H.Adj u v ∧ (u ≠ a ∧ u ≠ c ∧ u ≠ c') ∧
      (v ≠ a ∧ v ≠ c ∧ v ≠ c')) b x)
    (hb : b ≠ a ∧ b ≠ c ∧ b ≠ c') (hx : x ≠ a ∧ x ≠ c ∧ x ≠ c') (hac : a ≠ c) (hac' : a ≠ c')
    (hcc : c ≠ c') (h1 : H.Adj a c) (h2 : H.Adj c b) (h3 : H.Adj x c') :
    ∃ p : List U, IsTrack H p ∧ p.head? = some a ∧ p[1]? = some c ∧ p[2]? = some b ∧
      p.getLast? = some c' ∧ p[p.length - 2]? = some x := by
  obtain ⟨q, hqn, hqc, hq1, hq2⟩ := S58hA.rtg_track _
    (fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩) (fun u h => h.1.ne rfl) hr
  have hqv : ∀ z ∈ q, z ≠ a ∧ z ≠ c ∧ z ≠ c' := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    by_cases hi' : i + 1 < q.length
    · exact (List.isChain_iff_getElem.mp hqc i hi').2.1
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hq2
      have : q[i] = x := by rw [← Option.some_inj.mp hq2]; congr 1; omega
      rw [this]; exact hx
  have hq0 : 0 < q.length := by
    rcases q with _ | ⟨y, q⟩
    · simp at hq1
    · simp
  have hT := S58hA.track_join H q hqn (hqc.imp (fun u v h => h.1)) hq1 hq2
    (fun h => (hqv _ h).2.1 rfl) (fun h => (hqv _ h).2.2 rfl) hcc h2 h3
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq0] at hq1
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hq2
  have e1 := Option.some_inj.mp hq1
  have e2 := Option.some_inj.mp hq2
  refine ⟨a :: c :: (q ++ [c']), ⟨by simp, ?_, ?_⟩, rfl, rfl, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, hT.2.1⟩
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hac, fun h => (hqv _ h).1 rfl, hac', by simp⟩
  · exact List.IsChain.cons_cons h1 hT.2.2
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [List.getElem?_append_left hq0, List.getElem?_eq_getElem hq0, e1]
  · rw [List.getLast?_eq_getElem?]; simp
  · have hl : (a :: c :: (q ++ [c'])).length - 2 = q.length - 1 + 2 := by simp; omega
    rw [hl]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), e2]
theorem rtg_of_conn {U : Type*} (H : SimpleGraph U) (z₁ z₂ : U)
    (hc : (H.induce ({z₁, z₂} : Set U)ᶜ).Connected) (a b : U) (ha : a ≠ z₁ ∧ a ≠ z₂)
    (hb : b ≠ z₁ ∧ b ≠ z₂) :
    Relation.ReflTransGen (fun u v => H.Adj u v ∧ (u ≠ z₁ ∧ u ≠ z₂) ∧ (v ≠ z₁ ∧ v ≠ z₂)) a b := by
  have mem : ∀ u, u ∈ ({z₁, z₂} : Set U)ᶜ ↔ u ≠ z₁ ∧ u ≠ z₂ := by intro u; simp
  have hr := hc.preconnected ⟨a, (mem a).mpr ha⟩ ⟨b, (mem b).mpr hb⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ x y : (({z₁, z₂} : Set U)ᶜ : Set U),
      Relation.ReflTransGen (H.induce ({z₁, z₂} : Set U)ᶜ).Adj x y →
      Relation.ReflTransGen (fun u v => H.Adj u v ∧ (u ≠ z₁ ∧ u ≠ z₂) ∧ (v ≠ z₁ ∧ v ≠ z₂)) x.1 y.1 := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih => exact ih.tail ⟨hcd, (mem _).mp c.2, (mem _).mp d.2⟩
  exact key _ _ hr
theorem core56 {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (c₁ c₂ : U)
    (hne : c₁ ≠ c₂) (hnadj : ¬ H.Adj c₁ c₂) (hconn : (H.induce ({c₁, c₂} : Set U)ᶜ).Connected)
    (A₁ B₁ A₂ B₂ : Set U)
    (h₁ : ∀ x, H.Adj c₁ x ↔ x ∈ A₁ ∨ x ∈ B₁) (h₁d : Disjoint A₁ B₁)
    (h₂ : ∀ x, H.Adj c₂ x ↔ x ∈ A₂ ∨ x ∈ B₂) (h₂d : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB1 : B₁.Nonempty)
    (he₁ : ∀ a ∈ A₁, (H.induce ({c₁, a} : Set U)ᶜ).Connected)
    (hcov : ¬ ∃ z : U, (∀ a ∈ A₁, z = c₁ ∨ z = a) ∧ (∀ a ∈ A₂, z = c₂ ∨ z = a)) :
    (∃ p : List U, IsTrack H p ∧ ∃ a b x : U, p.head? = some a ∧ a ∈ A₁ ∧ p[1]? = some c₁ ∧
      p[2]? = some b ∧ b ∈ B₁ ∧ p.getLast? = some c₂ ∧ p[p.length - 2]? = some x ∧ x ∈ A₂) ∨
    (∃ p : List U, IsTrack H p ∧ ∃ a b x : U, p.head? = some a ∧ a ∈ A₂ ∧ p[1]? = some c₂ ∧
      p[2]? = some b ∧ b ∈ B₂ ∧ p.getLast? = some c₁ ∧ p[p.length - 2]? = some x ∧ x ∈ A₁) := by
  classical
  obtain ⟨y₁, hy₁⟩ := hB1
  have adjA1 : ∀ z ∈ A₁, H.Adj c₁ z := fun z hz => (h₁ z).mpr (Or.inl hz)
  have adjB1 : ∀ z ∈ B₁, H.Adj c₁ z := fun z hz => (h₁ z).mpr (Or.inr hz)
  have adjA2 : ∀ z ∈ A₂, H.Adj c₂ z := fun z hz => (h₂ z).mpr (Or.inl hz)
  have adjB2 : ∀ z ∈ B₂, H.Adj c₂ z := fun z hz => (h₂ z).mpr (Or.inr hz)
  have ne1 : ∀ z, H.Adj c₁ z → z ≠ c₁ ∧ z ≠ c₂ :=
    fun z hz => ⟨hz.ne.symm, fun e => hnadj (e ▸ hz)⟩
  have ne2 : ∀ z, H.Adj c₂ z → z ≠ c₂ ∧ z ≠ c₁ :=
    fun z hz => ⟨hz.ne.symm, fun e => hnadj (e ▸ hz.symm)⟩
  obtain ⟨x₁, hx₁, x₂', hx₂', hx12⟩ : ∃ x₁ ∈ A₁, ∃ x₂ ∈ A₂, x₁ ≠ x₂ := by
    by_contra h; push Not at h
    obtain ⟨a, ha⟩ := hA₁
    obtain ⟨b0, hb0⟩ := hA₂
    exact hcov ⟨a, fun a' ha' => Or.inr ((h a ha b0 hb0).trans (h a' ha' b0 hb0).symm),
      fun b hb => Or.inr (h a ha b hb)⟩
  have hy1x1 : y₁ ≠ x₁ := fun e => Set.disjoint_left.mp h₁d (e ▸ hx₁) hy₁
  have hyc := ne1 y₁ (adjB1 y₁ hy₁)
  have hPath := rtg_of_conn H c₁ x₁ (he₁ x₁ hx₁) y₁ x₂' ⟨hyc.1, hy1x1⟩
    ⟨(ne2 x₂' (adjA2 x₂' hx₂')).2, hx12.symm⟩
  let T : U → Prop := fun z => H.Adj c₂ z
  let Pstep : U → U → Prop := fun u v =>
    (H.Adj u v ∧ (u ≠ c₁ ∧ u ≠ x₁) ∧ (v ≠ c₁ ∧ v ≠ x₁)) ∧ ¬ T u
  obtain ⟨pn, hpnT, hP⟩ : ∃ pn, T pn ∧ Relation.ReflTransGen Pstep y₁ pn := by
    by_cases hyT : T y₁
    · exact ⟨y₁, hyT, Relation.ReflTransGen.refl⟩
    obtain ⟨m, t', hm, hmt, ht', hmT⟩ := first_hit T hyT hPath (adjA2 x₂' hx₂')
    exact ⟨t', ht', (rmono (fun u v h => ⟨h.1, h.2.1⟩) hm).tail ⟨hmt, hmT⟩⟩
  let Pgood : U → Prop := fun z => z ≠ c₁ ∧ z ≠ x₁ ∧ z ≠ c₂
  have hPg : ∀ u v, Pstep u v → Pgood u → Pgood v := by
    intro u v h _
    exact ⟨h.1.2.2.1, h.1.2.2.2, fun e => h.2 (by show H.Adj c₂ u; rw [← e]; exact h.1.1.symm)⟩
  have hy1g : Pgood y₁ := ⟨hyc.1, hy1x1, hyc.2⟩
  have hx1c1 : x₁ ≠ c₁ := (ne1 x₁ (adjA1 x₁ hx₁)).1
  have hx1c2 : x₁ ≠ c₂ := (ne1 x₁ (adjA1 x₁ hx₁)).2
  have hx2c2 : x₂' ≠ c₂ := (ne2 x₂' (adjA2 x₂' hx₂')).1
  have hx2c1 : x₂' ≠ c₁ := (ne2 x₂' (adjA2 x₂' hx₂')).2
  have hpg := (restrict_fwd Pgood hPg hy1g hP).2
  rcases (h₂ pn).mp hpnT with hpA | hpB
  · 
    left
    have hr := rmono (fun u v (h : Pstep u v ∧ Pgood u ∧ Pgood v) =>
      (⟨h.1.1.1, ⟨h.2.1.2.1, h.2.1.1, h.2.1.2.2⟩, ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩⟩ :
        H.Adj u v ∧ (u ≠ x₁ ∧ u ≠ c₁ ∧ u ≠ c₂) ∧ (v ≠ x₁ ∧ v ≠ c₁ ∧ v ≠ c₂)))
      (restrict_fwd Pgood hPg hy1g hP).1
    obtain ⟨p, hp, h0, h1, h2, hl, hx⟩ := mk_track H hr ⟨hy1x1, hyc.1, hyc.2⟩
      ⟨hpg.2.1, hpg.1, hpg.2.2⟩ hx1c1 hx1c2 hne (adjA1 x₁ hx₁).symm (adjB1 y₁ hy₁)
      (adjA2 pn hpA).symm
    exact ⟨p, hp, x₁, y₁, pn, h0, hx₁, h1, h2, hy₁, hl, hx, hpA⟩
  have hpnA2 : pn ∉ A₂ := fun h => Set.disjoint_left.mp h₂d h hpB
  let Pset : U → Prop := fun w => Relation.ReflTransGen Pstep y₁ w ∧ Relation.ReflTransGen Pstep w pn
  have Pset_good : ∀ w, Pset w → Pgood w := fun w hw => (restrict_fwd Pgood hPg hy1g hw.1).2
  have Pset_A2 : ∀ w, Pset w → w ∉ A₂ := fun w hw =>
    (restrict_bwd (fun z => z ∉ A₂) (fun u v h hu => h.2 (adjA2 u hu)) hpnA2 hw.2).2
  have seg2 : ∀ w, Pset w → Relation.ReflTransGen (fun u v => H.Adj u v ∧
      (u ≠ x₂' ∧ u ≠ c₂ ∧ u ≠ c₁) ∧ (v ≠ x₂' ∧ v ≠ c₂ ∧ v ≠ c₁)) w pn := by
    intro w hw
    have h1 := (restrict_fwd Pgood hPg (Pset_good w hw) hw.2).1
    have h2 := (restrict_bwd (fun z => z ≠ x₂') (fun u v h e => h.1.2 (by show H.Adj c₂ u; rw [e]; exact adjA2 x₂' hx₂'))
      (fun e => hpnA2 (by rw [e]; exact hx₂')) h1).1
    exact rmono (fun u v h => ⟨h.1.1.1.1, ⟨h.2.1, h.1.2.1.2.2, h.1.2.1.1⟩,
      ⟨h.2.2, h.1.2.2.2.2, h.1.2.2.1⟩⟩) h2
  have hsym3 : ∀ (a b c : U) (u v : U), (H.Adj u v ∧ (u ≠ a ∧ u ≠ b ∧ u ≠ c) ∧ (v ≠ a ∧ v ≠ b ∧ v ≠ c)) →
      (H.Adj v u ∧ (v ≠ a ∧ v ≠ b ∧ v ≠ c) ∧ (u ≠ a ∧ u ≠ b ∧ u ≠ c)) :=
    fun a b c u v h => ⟨h.1.symm, h.2.2, h.2.1⟩
  by_cases h5a : ∃ m ∈ A₁, Pset m
  · 
    right
    obtain ⟨m, hmA, hm⟩ := h5a
    have hmg := Pset_good m hm
    obtain ⟨p, hp, h0, h1, h2, hl, hx⟩ := mk_track H (rsymm (hsym3 x₂' c₂ c₁) (seg2 m hm))
      ⟨fun e => hpnA2 (by rw [e]; exact hx₂'), hpg.2.2, hpg.1⟩ ⟨fun e => Pset_A2 m hm (by rw [e]; exact hx₂'), hmg.2.2, hmg.1⟩
      hx2c2 hx2c1 hne.symm (adjA2 x₂' hx₂').symm (adjB2 pn hpB) (adjA1 m hmA).symm
    exact ⟨p, hp, x₂', pn, m, h0, hx₂', h1, h2, hpB, hl, hx, hmA⟩
  push Not at h5a
  have hQ0 := rtg_of_conn H c₁ c₂ hconn y₁ x₁ hyc ⟨hx1c1, hx1c2⟩
  let T' : U → Prop := fun z => z ∈ A₁ ∨ z ∈ A₂
  have hyT' : ¬ T' y₁ := by
    rintro (h | h)
    · exact Set.disjoint_left.mp h₁d h hy₁
    · exact Pset_A2 y₁ ⟨Relation.ReflTransGen.refl, hP⟩ h
  obtain ⟨m', q, hm', hm'q, hqT', hm'T'⟩ := first_hit T' hyT' hQ0 (Or.inl hx₁)
  let Qstep : U → U → Prop := fun u v => (H.Adj u v ∧ (u ≠ c₁ ∧ u ≠ c₂) ∧ (v ≠ c₁ ∧ v ≠ c₂)) ∧ ¬ T' v
  have hQ1 : Relation.ReflTransGen Qstep q y₁ := by
    refine Relation.ReflTransGen.head ⟨⟨hm'q.1.symm, hm'q.2.2, hm'q.2.1⟩, hm'T'⟩ ?_
    have := rsymm (fun u v (h : (H.Adj u v ∧ (u ≠ c₁ ∧ u ≠ c₂) ∧ (v ≠ c₁ ∧ v ≠ c₂)) ∧ ¬ T' u ∧ ¬ T' v) =>
      (⟨⟨h.1.1.symm, h.1.2.2, h.1.2.1⟩, h.2.2, h.2.1⟩ :
        (H.Adj v u ∧ (v ≠ c₁ ∧ v ≠ c₂) ∧ (u ≠ c₁ ∧ u ≠ c₂)) ∧ ¬ T' v ∧ ¬ T' u)) hm'
    exact rmono (fun u v h => ⟨h.1, h.2.2⟩) this
  have hqP : ¬ Pset q := by
    intro h
    rcases hqT' with h' | h'
    · exact h5a q h' h
    · exact Pset_A2 q h h'
  obtain ⟨m'', r, hqm'', hm''r, hrP, -⟩ :=
    first_hit Pset hqP hQ1 (⟨Relation.ReflTransGen.refl, hP⟩ : Pset y₁)
  have hQQ : Relation.ReflTransGen Qstep q r := (rmono (fun u v h => h.1) hqm'').tail hm''r
  have hqc : q ≠ c₁ ∧ q ≠ c₂ := hm'q.2.2
  have segQ : ∀ z, T' z → q ≠ z → Relation.ReflTransGen (fun u v => H.Adj u v ∧
      (u ≠ z ∧ u ≠ c₁ ∧ u ≠ c₂) ∧ (v ≠ z ∧ v ≠ c₁ ∧ v ≠ c₂)) q r := by
    intro z hz hqz
    have := (restrict_fwd (fun w => w ≠ z) (fun u v h _ e => h.2 (by rw [e]; exact hz)) hqz hQQ).1
    exact rmono (fun u v h => ⟨h.1.1.1, ⟨h.2.1, h.1.1.2.1.1, h.1.1.2.1.2⟩,
      ⟨h.2.2, h.1.1.2.2.1, h.1.1.2.2.2⟩⟩) this
  by_cases hcase : q ∈ A₁ ∧ x₂' ≠ q
  · right
    have hQ2 := rmono (fun u v (h : H.Adj u v ∧ (u ≠ x₂' ∧ u ≠ c₁ ∧ u ≠ c₂) ∧ (v ≠ x₂' ∧ v ≠ c₁ ∧ v ≠ c₂)) =>
      (⟨h.1, ⟨h.2.1.1, h.2.1.2.2, h.2.1.2.1⟩, ⟨h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩ :
        H.Adj u v ∧ (u ≠ x₂' ∧ u ≠ c₂ ∧ u ≠ c₁) ∧ (v ≠ x₂' ∧ v ≠ c₂ ∧ v ≠ c₁)))
      (segQ x₂' (Or.inr hx₂') hcase.2.symm)
    have hr := (rsymm (hsym3 x₂' c₂ c₁) (seg2 r hrP)).trans (rsymm (hsym3 x₂' c₂ c₁) hQ2)
    obtain ⟨p, hp, h0, h1, h2, hl, hx⟩ := mk_track H hr
      ⟨fun e => hpnA2 (by rw [e]; exact hx₂'), hpg.2.2, hpg.1⟩ ⟨hcase.2.symm, hqc.2, hqc.1⟩
      hx2c2 hx2c1 hne.symm (adjA2 x₂' hx₂').symm (adjB2 pn hpB) (adjA1 q hcase.1).symm
    exact ⟨p, hp, x₂', pn, q, h0, hx₂', h1, h2, hpB, hl, hx, hcase.1⟩
  · left
    have hq2 : q ∈ A₂ ∧ x₁ ≠ q := by
      push Not at hcase
      by_cases hqA1 : q ∈ A₁
      · have e := hcase hqA1
        exact ⟨e ▸ hx₂', fun e' => hx12 (e'.trans e.symm)⟩
      · exact ⟨hqT'.resolve_left hqA1, fun e => hqA1 (e ▸ hx₁)⟩
    have seg1 := rmono (fun u v (h : Pstep u v ∧ Pgood u ∧ Pgood v) =>
      (⟨h.1.1.1, ⟨h.2.1.2.1, h.2.1.1, h.2.1.2.2⟩, ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩⟩ :
        H.Adj u v ∧ (u ≠ x₁ ∧ u ≠ c₁ ∧ u ≠ c₂) ∧ (v ≠ x₁ ∧ v ≠ c₁ ∧ v ≠ c₂)))
      (restrict_fwd Pgood hPg hy1g hrP.1).1
    have hr := seg1.trans (rsymm (hsym3 x₁ c₁ c₂) (segQ x₁ (Or.inl hx₁) hq2.2.symm))
    obtain ⟨p, hp, h0, h1, h2, hl, hx⟩ := mk_track H hr ⟨hy1x1, hyc.1, hyc.2⟩
      ⟨hq2.2.symm, hqc.1, hqc.2⟩ hx1c1 hx1c2 hne (adjA1 x₁ hx₁).symm (adjB1 y₁ hy₁)
      (adjA2 q hq2.1).symm
    exact ⟨p, hp, x₁, y₁, q, h0, hx₁, h1, h2, hy₁, hl, hx, hq2.1⟩
end S58h56
open S58h56 in
theorem solution {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (c₁ c₂ : U)
    (hne : c₁ ≠ c₂) (hnadj : ¬ H.Adj c₁ c₂) (hconn : (H.induce ({c₁, c₂} : Set U)ᶜ).Connected)
    (A₁ B₁ A₂ B₂ : Set U)
    (h₁ : ∀ x, H.Adj c₁ x ↔ x ∈ A₁ ∨ x ∈ B₁) (h₁d : Disjoint A₁ B₁)
    (h₂ : ∀ x, H.Adj c₂ x ↔ x ∈ A₂ ∨ x ∈ B₂) (h₂d : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B₁.Nonempty ∨ B₂.Nonempty)
    (he₁ : ∀ a ∈ A₁, (H.induce ({c₁, a} : Set U)ᶜ).Connected)
    (he₂ : ∀ a ∈ A₂, (H.induce ({c₂, a} : Set U)ᶜ).Connected)
    (hcov : ¬ ∃ z : U, (∀ a ∈ A₁, z = c₁ ∨ z = a) ∧ (∀ a ∈ A₂, z = c₂ ∨ z = a)) :
    (∃ p : List U, IsTrack H p ∧ ∃ a b x : U, p.head? = some a ∧ a ∈ A₁ ∧ p[1]? = some c₁ ∧
      p[2]? = some b ∧ b ∈ B₁ ∧ p.getLast? = some c₂ ∧ p[p.length - 2]? = some x ∧ x ∈ A₂) ∨
    (∃ p : List U, IsTrack H p ∧ ∃ a b x : U, p.head? = some a ∧ a ∈ A₂ ∧ p[1]? = some c₂ ∧
      p[2]? = some b ∧ b ∈ B₂ ∧ p.getLast? = some c₁ ∧ p[p.length - 2]? = some x ∧ x ∈ A₁) := by
  rcases hB with hB1 | hB2
  · exact core56 H c₁ c₂ hne hnadj hconn A₁ B₁ A₂ B₂ h₁ h₁d h₂ h₂d hA₁ hA₂ hB1 he₁ hcov
  · have hconn' : (H.induce ({c₂, c₁} : Set U)ᶜ).Connected := by
      rw [Set.pair_comm]; exact hconn
    exact (core56 H c₂ c₁ hne.symm (fun h => hnadj h.symm) hconn' A₂ B₂ A₁ B₁ h₂ h₂d h₁ h₁d hA₂ hA₁
      hB2 he₂ (fun ⟨z, h1, h2⟩ => hcov ⟨z, h2, h1⟩)).symm
