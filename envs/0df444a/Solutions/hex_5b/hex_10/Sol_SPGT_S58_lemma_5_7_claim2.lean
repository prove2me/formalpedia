-- Prove2me | solution 1 for SPGT.S58.lemma_5_7_claim2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:47:23.430421+00:00
-- url     : https://prove2.me/submissions/603c86e0-084c-4f15-b91c-0e401f9db2c4

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision
import Theorems.hex_99.hex_b6.Thm_SPGT_S58_lemma_5_6
import Theorems.hex_4c.hex_95.Thm_SPGT_S58_subdiv_sep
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
namespace S58hC
open S58hA
theorem hnoR {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (q : List U) (hqn : q.Nodup) (hqc : q.IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    {c₁ c₂ a₁ a₂ : U} (h1 : q.head? = some a₁) (h2 : q.getLast? = some a₂) (n1 : c₁ ∉ q)
    (n2 : c₂ ∉ q) (h12 : c₁ ≠ c₂) (j1 : H.Adj c₁ a₁) (j2 : H.Adj a₂ c₂) (hx1 : s(c₁, a₁) ∈ X)
    (hx2 : s(a₂, c₂) ∈ X) (hev : Even (q.length + 1)) (h4 : 4 ≤ q.length + 1) : False := by
  have hT := track_join H q hqn (hqc.imp (fun a b h => h.1)) h1 h2 n1 n2 h12 j1 j2
  set T := c₁ :: (q ++ [c₂]) with hTdef
  have hlen : T.length = q.length + 2 := by simp [T]
  have hq0 : 0 < q.length := by
    rcases q with _ | ⟨x, q⟩
    · simp at h1
    · simp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq0] at h1
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h2
  have hqa1 := Option.some_inj.mp h1
  have hqa2 := Option.some_inj.mp h2
  have g0 : T[0]'(by omega) = c₁ := rfl
  have gi : ∀ i (hi : i < q.length), T[i + 1]'(by omega) = q[i] := by
    intro i hi; simp [T, List.getElem_append_left hi]
  have gl : T[q.length + 1]'(by omega) = c₂ := by simp [T]
  obtain ⟨h, hh, hhX⟩ := hno T hT
    (by rw [hlen, show q.length + 2 - 1 = q.length + 1 by omega]; exact hev)
    (by rw [hlen]; omega) s(c₁, a₁) s(a₂, c₂)
    (by rw [tel_head T (by omega), g0, gi 0 hq0, hqa1])
    (by
      rw [tel_last T (by omega)]
      have e1 : T[T.length - 2]'(by omega) = T[(q.length - 1) + 1]'(by omega) := by
        congr 1; omega
      have e2 : T[T.length - 1]'(by omega) = T[q.length + 1]'(by omega) := by
        congr 1; omega
      rw [e1, e2, gi _ (by omega), gl, hqa2])
    hx1 hx2
  obtain ⟨i, hi, hi0, rfl⟩ := (mem_tel_inner _ _).mp hh
  have e1 : T[i] = q[i - 1]'(by omega) := by
    have : T[i] = T[(i - 1) + 1]'(by omega) := by congr 1; omega
    rw [this, gi _ (by omega)]
  have e2 : T[i + 1] = q[i]'(by omega) := gi _ (by omega)
  rw [e1, e2] at hhX
  have hc := List.isChain_iff_getElem.mp hqc (i - 1) (by omega)
  have e3 : q[i - 1 + 1]'(by omega) = q[i]'(by omega) := by congr 1; omega
  rw [e3] at hc
  exact hc.2 hhX
theorem restrict_fwd {W : Type*} {R : W → W → Prop} (P : W → Prop) (hR : ∀ u v, R u v → P u → P v)
    {s t : W} (hs : P s) (h : Relation.ReflTransGen R s t) :
    Relation.ReflTransGen (fun u v => R u v ∧ P u ∧ P v) s t ∧ P t := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hs⟩
  | @tail b c _ hbc ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨h1.tail ⟨hbc, h2, hR _ _ hbc h2⟩, hR _ _ hbc h2⟩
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
theorem conn2 {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) {a b : U} (hab : H.Adj a b) (x y : U) (hx : x ≠ a ∧ x ≠ b)
    (hy : y ≠ a ∧ y ≠ b) :
    Relation.ReflTransGen (fun u w => H.Adj u w ∧ u ≠ a ∧ u ≠ b ∧ w ≠ a ∧ w ≠ b) x y := by
  by_contra hxy
  obtain ⟨u, v, huv, i, j, k, hij, hjk, hk, hi', hk', -⟩ :=
    SPGT.S58.subdiv_sep J hJ H φ P hS a b x y hx hy hxy
  rw [List.getElem?_eq_getElem (by omega)] at hi' hk'
  have := adj_consec hS huv hab (i := i) (k := k) (by omega) hk (Option.some_inj.mp hi')
    (Option.some_inj.mp hk')
  omega
end S58hC
open StrongPerfectGraph.LineGraph SPGT
namespace S58rB
open S58hA S58hC
theorem chain_mem {α : Type*} {R : α → α → Prop} {Q : α → Prop} (hR : ∀ a b, R a b → Q a)
    (q : List α) (hc : q.IsChain R) {y : α} (hl : q.getLast? = some y) (hy : Q y) :
    ∀ z ∈ q, Q z := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  by_cases hi' : i + 1 < q.length
  · exact hR _ _ (List.isChain_iff_getElem.mp hc i hi')
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
    have : q[i] = y := by rw [← Option.some_inj.mp hl]; congr 1; omega
    rw [this]; exact hy
theorem hnoC {U : Type*} (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (q : List U) (hqn : q.Nodup) (hqc : q.IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    {c₁ c₂ a₁ a₂ : U} (h1 : q.head? = some a₁) (h2 : q.getLast? = some a₂) (n1 : c₁ ∉ q)
    (n2 : c₂ ∉ q) (h12 : c₁ ≠ c₂) (j1 : H.Adj c₁ a₁) (j2 : H.Adj a₂ c₂) (hx1 : s(c₁, a₁) ∈ X)
    (hx2 : s(a₂, c₂) ∈ X) (hcc : col c₁ = col c₂) (h3 : 2 ≤ q.length) : False := by
  have hT := track_join H q hqn (hqc.imp (fun a b h => h.1)) h1 h2 n1 n2 h12 j1 j2
  have hcp := col_chain H col hcol _ hT.2.2 (q.length + 1) (by simp)
  have el : (c₁ :: (q ++ [c₂]))[q.length + 1]'(by simp) = c₂ := by simp
  rw [el] at hcp
  have e0 : (c₁ :: (q ++ [c₂]))[0]'(by simp) = c₁ := rfl
  rw [e0, hcc] at hcp
  have hev : Even (q.length + 1) := by
    rw [← ZMod.natCast_eq_zero_iff_even]
    linear_combination -hcp
  exact hnoR H X hno q hqn hqc h1 h2 n1 n2 h12 j1 j2 hx1 hx2 hev
    (by obtain ⟨r, hr⟩ := hev; omega)
theorem zmod2_or {a b c : ZMod 2} (h : b ≠ c) : a = b ∨ a = c := by
  revert a b c; decide
theorem third_nbr {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W}
    (hJ : IsThreeConn J) (u v w : W) (hu : u ≠ v ∧ u ≠ w) : ∃ x, J.Adj u x ∧ x ≠ v ∧ x ≠ w := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({u, v, w} : Finset W) := by
    by_contra h; push Not at h
    have h1 := Finset.card_le_card (show (Finset.univ : Finset W) ⊆ {u, v, w} from fun z _ => h z)
    have h2 : ({u, v, w} : Finset W).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ] at h1; have := hJ.1; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hc := hJ.2 {v, w} Finset.card_le_two
  have hmem : ∀ t, t ∈ ((↑({v, w} : Finset W) : Set W)ᶜ) ↔ t ≠ v ∧ t ≠ w := by intro t; simp
  obtain ⟨p⟩ := hc.preconnected ⟨u, (hmem u).2 hu⟩ ⟨z, (hmem z).2 ⟨hz.2.1, hz.2.2⟩⟩
  cases p with
  | nil => exact (hz.1 rfl).elim
  | cons h _ => exact ⟨_, h, ((hmem _).1 (Subtype.prop _)).1, ((hmem _).1 (Subtype.prop _)).2⟩
section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
  {P : W → W → List U} (hS : IsSubdivisionVia J H φ P)
include hS
theorem mem_same {u v u' v' : W} (huv : J.Adj u v) (hs : s(u', v') = s(u, v)) (z : U) :
    z ∈ P u' v' ↔ z ∈ P u v := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [revP hS huv, List.mem_reverse]
theorem nbr_on {w x : W} (hwx : J.Adj w x) {z y : U} (hz : z ∈ P w x) (hr : z ∉ Set.range φ)
    (hzy : H.Adj z y) : y ∈ P w x := by
  obtain ⟨w', x', hwx', j, hj, hz', hy'⟩ := edge_track hS hzy
  have hzm : z ∈ P w' x' := hz' ▸ List.getElem_mem _
  by_cases hs : s(w', x') = s(w, x)
  · exact (mem_same hS hwx hs y).mp (hy' ▸ List.getElem_mem _)
  · exact absurd (common_range hS hwx' hwx hs hzm hz) hr
theorem nbr_int {u v : W} (huv : J.Adj u v) {z y : U} (hz : z ∈ P u v) (h1 : z ≠ φ u)
    (h2 : z ≠ φ v) (hzy : H.Adj z y) : y ∈ P u v := by
  refine nbr_on hS huv hz ?_ hzy
  rintro ⟨t, rfl⟩
  rcases phi_mem hS huv hz with rfl | rfl
  exacts [h1 rfl, h2 rfl]
theorem inner_nbr {u v : W} (huv : J.Adj u v) {j : ℕ} (h0 : 0 < j) (hj : j + 1 < (P u v).length)
    {y : U} (hy : H.Adj (P u v)[j] y) :
    ∃ j' : ℕ, ∃ hj' : j' < (P u v).length, (j' + 1 = j ∨ j' = j + 1) ∧ (P u v)[j'] = y := by
  have hm := nbr_on hS huv (List.getElem_mem _) (inner_not_range hS huv h0 hj) hy
  obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hm
  rcases adj_consec hS huv hy (i := j) (k := j') (by omega) hj' rfl rfl with h | h
  · exact ⟨j', hj', Or.inr h.symm, rfl⟩
  · exact ⟨j', hj', Or.inl h, rfl⟩
theorem in_edge {u v : W} (huv : J.Adj u v) {j j' : ℕ} (hj : j < (P u v).length)
    (hj' : j' < (P u v).length) (hadj : H.Adj (P u v)[j] (P u v)[j']) :
    s((P u v)[j], (P u v)[j']) ∈ trackEdges (P u v) := by
  show _ ∈ trackEdgeList _
  rw [mem_tel]
  rcases adj_consec hS huv hadj hj hj' rfl rfl with h | h
  · subst h; exact ⟨j, hj', rfl⟩
  · subst h; exact ⟨j', hj, Sym2.eq_swap⟩
theorem int_edge {u v : W} (huv : J.Adj u v) {j : ℕ} (h0 : 0 < j) (hj : j + 1 < (P u v).length)
    {y : U} (hy : H.Adj (P u v)[j] y) : s((P u v)[j], y) ∈ trackEdges (P u v) := by
  obtain ⟨j', hj', -, rfl⟩ := inner_nbr hS huv h0 hj hy
  exact in_edge hS huv (by omega) hj' hy
theorem same_branch {u v u' v' : W} (huv : J.Adj u v) (huv' : J.Adj u' v') {c₁ c₂ : U}
    (hne : c₁ ≠ c₂) (h1 : c₁ ∈ P u v) (h2 : c₂ ∈ P u v) (h1' : c₁ ∈ P u' v')
    (h2' : c₂ ∈ P u' v') : s(u', v') = s(u, v) := by
  by_contra hs
  obtain ⟨p, rfl⟩ := common_range hS huv' huv hs h1' h1
  obtain ⟨q, rfl⟩ := common_range hS huv' huv hs h2' h2
  have hpq : p ≠ q := fun h => hne (by rw [h])
  exact hs ((sym2_of hpq (phi_mem hS huv' h1') (phi_mem hS huv' h2')).symm.trans
    (sym2_of hpq (phi_mem hS huv h1) (phi_mem hS huv h2)))
theorem mem_end0 {u v : W} (huv : J.Adj u v) : φ u ∈ P u v := List.mem_of_getElem? (headP hS huv)
theorem mem_end1 {u v : W} (huv : J.Adj u v) : φ v ∈ P u v := List.mem_of_getElem? (lastP hS huv)
theorem get0 {u v : W} (huv : J.Adj u v) : (P u v)[0]'(by have := lenP hS huv; omega) = φ u := by
  have := headP hS huv
  rw [List.getElem?_eq_getElem (by have := lenP hS huv; omega)] at this
  exact Option.some_inj.mp this
theorem between {u v : W} (huv : J.Adj u v) {i k : ℕ} (hik : i < k) (hk : k < (P u v).length)
    {u' v' : W} (huv' : J.Adj u' v') {i' j' k' : ℕ} (h1 : i' < j') (h2 : j' < k')
    (h3 : k' < (P u' v').length) {t : U} (e1 : (P u' v')[i']? = some ((P u v)[i]'(by omega)))
    (e2 : (P u' v')[k']? = some ((P u v)[k])) (et : (P u' v')[j']? = some t) :
    ∃ j, ∃ hj : j < (P u v).length, i < j ∧ j < k ∧ (P u v)[j] = t := by
  have nd := nodupP hS huv
  have hne : (P u v)[i]'(by omega) ≠ (P u v)[k] := fun h => by
    have := (nd.getElem_inj_iff).mp h; omega
  have hs := same_branch hS huv huv' hne (List.getElem_mem _) (List.getElem_mem _)
    (List.mem_of_getElem? e1) (List.mem_of_getElem? e2)
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [List.getElem?_eq_getElem (by omega)] at e1 e2 et
    have a1 := (nd.getElem_inj_iff).mp (Option.some_inj.mp e1)
    have a2 := (nd.getElem_inj_iff).mp (Option.some_inj.mp e2)
    exact ⟨j', by omega, by omega, by omega, Option.some_inj.mp et⟩
  · exfalso
    rw [revP hS huv] at e1 e2 h3
    rw [List.length_reverse] at h3
    rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)] at e1 e2
    have a1 := (nd.getElem_inj_iff).mp (Option.some_inj.mp e1)
    have a2 := (nd.getElem_inj_iff).mp (Option.some_inj.mp e2)
    omega
theorem getn {u v : W} (huv : J.Adj u v) :
    (P u v)[(P u v).length - 1]'(by have := lenP hS huv; omega) = φ v := by
  have := lastP hS huv
  rw [List.getElem?_eq_getElem (by have := lenP hS huv; omega)] at this
  exact Option.some_inj.mp this
end
theorem chain_app {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} (h1 : l₁.IsChain R)
    (h2 : l₂.IsChain R) {x y : α} (hx : l₁.getLast? = some x) (hy : l₂.head? = some y)
    (hxy : R x y) : (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun a ha b hb => ?_⟩
  rw [hx] at ha; rw [hy] at hb
  cases ha; cases hb; exact hxy
theorem head_app {α : Type*} {l₁ l₂ : List α} {x : α} (h : l₁.head? = some x) :
    (l₁ ++ l₂).head? = some x := by
  rw [List.head?_append, h]; rfl
theorem last_app {α : Type*} {l₁ l₂ : List α} {x : α} (h : l₂.getLast? = some x) :
    (l₁ ++ l₂).getLast? = some x := by
  rw [List.getLast?_append, h]; rfl
theorem final_same {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {u v w : W} (huv : J.Adj u v)
    (hj1 : H.Adj (φ u) (φ w)) (hj2 : H.Adj (φ v) (φ w)) (ha2 : s(φ v, φ w) ∈ X)
    (haB : φ w ∉ P u v)
    (hXa : ∀ e ∈ X, e ∈ trackEdges (P u v) ∨ e = s(φ u, φ w) ∨ e = s(φ v, φ w))
    (D : List U) (c d : U) (hDn : D.Nodup) (hcD : c ∉ D)
    (hDc : D.IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (hD0 : D.head? = some (φ u)) (hDl : D.getLast? = some d) (hdc : H.Adj d c)
    (hdcX : s(d, c) ∈ X) (hDB : ∀ z ∈ D, z ∈ P u v ∧ z ≠ φ v) (hcB : c ∈ P u v ∧ c ≠ φ v) :
    False := by
  classical
  have hwu : w ≠ u := fun h => haB (by rw [h]; exact mem_end0 hS huv)
  have huv' : u ≠ v := huv.ne
  have c12 : φ u ≠ φ v := fun h => huv' (hS.1 h)
  have edgeB : ∀ p q, s(p, q) ∈ trackEdges (P u v) → p ∈ P u v := by
    intro p q h
    obtain ⟨i, hi, he⟩ := (mem_tel _ _).mp h
    rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> exact List.getElem_mem _
  have nonX1 : ∀ p q, p ∉ P u v → p ≠ φ w → s(p, q) ∉ X := by
    intro p q hp hpa hx
    rcases hXa _ hx with h | h | h
    · exact hp (edgeB p q h)
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hp (h1 ▸ mem_end0 hS huv)
      · exact hpa h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hp (h1 ▸ mem_end1 hS huv)
      · exact hpa h1
  have nonX2 : ∀ p q, p ∉ P u v → q ∉ P u v → s(p, q) ∉ X := by
    intro p q hp hq hx
    rcases hXa _ hx with h | h | h
    · exact hp (edgeB p q h)
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact hp (h1 ▸ mem_end0 hS huv)
      · exact hq (h1 ▸ mem_end0 hS huv)
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact hp (h1 ▸ mem_end1 hS huv)
      · exact hq (h1 ▸ mem_end1 hS huv)
  obtain ⟨x, hux, hxv, hxw⟩ := third_nbr hJ u v w ⟨huv', hwu.symm⟩
  have hlx := lenP hS hux
  have hcy : H.Adj (φ u) ((P u x)[1]'(by omega)) := by
    have := List.isChain_iff_getElem.mp (chainP hS hux) 0 (by omega)
    rwa [get0 hS hux] at this
  have hyB : (P u x)[1]'(by omega) ∉ P u v := by
    intro hm
    have hmx : (P u x)[1]'(by omega) ∈ P u x := List.getElem_mem _
    have hs : s(u, x) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hxv h
      · exact huv' h
    obtain ⟨t, ht⟩ := common_range hS hux huv hs hmx hm
    rcases phi_mem hS hux (ht ▸ hmx) with rfl | rfl
    · have := (List.Nodup.getElem_inj_iff (nodupP hS hux)).mp ((get0 hS hux).trans ht)
      omega
    · rcases phi_mem hS huv (ht ▸ hm) with h | h
      · exact hux.ne h.symm
      · exact hxv h
  have hya : (P u x)[1]'(by omega) ≠ φ w := by
    intro h
    have : φ w ∈ P u x := h ▸ List.getElem_mem _
    rcases phi_mem hS hux this with h' | h'
    exacts [hwu h', hxw h'.symm]
  generalize (P u x)[1]'(by omega) = y at hcy hyB hya
  have hy1 : y ≠ φ u := hcy.ne.symm
  have hy2 : y ≠ φ v := fun h => hyB (h ▸ mem_end1 hS huv)
  have ha_1 : φ w ≠ φ u := hj1.ne.symm
  have ha_2 : φ w ≠ φ v := hj2.ne.symm
  have hnb : ∀ a b, H.Adj a b → a ∉ P u v → b ≠ φ u → b ≠ φ v → b ∉ P u v := by
    intro a b hab ha hb1 hb2 hb
    exact ha (nbr_int hS huv hb hb1 hb2 hab.symm)
  have hR1 : Relation.ReflTransGen
      (fun a b => H.Adj a b ∧ a ≠ φ u ∧ a ≠ φ v ∧ b ≠ φ u ∧ b ≠ φ v) (φ w) y := by
    by_contra hxy
    obtain ⟨u', v', huv'', i, j, k, hij, hjk, hk, hi, hk', hj⟩ :=
      SPGT.S58.subdiv_sep J hJ H φ P hS (φ u) (φ v) (φ w) y ⟨ha_1, ha_2⟩ ⟨hy1, hy2⟩ hxy
    have hs := same_branch hS huv huv'' c12 (mem_end0 hS huv) (mem_end1 hS huv)
      (List.mem_of_getElem? hi) (List.mem_of_getElem? hk')
    rcases hj with hj | hj
    · exact haB ((mem_same hS huv hs _).mp (List.mem_of_getElem? hj))
    · exact hyB ((mem_same hS huv hs _).mp (List.mem_of_getElem? hj))
  obtain ⟨hR1', -⟩ := restrict_fwd (fun z => z ∉ P u v)
    (fun a b h ha => hnb a b h.1 ha h.2.2.2.1 h.2.2.2.2) haB hR1
  obtain ⟨La, hLn, hLc, hL1, hL2⟩ := rtg_track _
    (fun a b h => ⟨⟨h.1.1.symm, h.1.2.2.2.1, h.1.2.2.2.2, h.1.2.1, h.1.2.2.1⟩, h.2.2, h.2.1⟩)
    (fun a h => h.1.1.ne rfl) hR1'
  have hLB : ∀ z ∈ La, z ∉ P u v := by
    intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
    by_cases hi' : i + 1 < La.length
    · exact (List.isChain_iff_getElem.mp hLc i hi').2.1
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hL2
      have : La[i] = y := by rw [← Option.some_inj.mp hL2]; congr 1; omega
      rw [this]; exact hyB
  have hR2 := conn2 J hJ H φ P hS hj1 y (φ v) ⟨hy1, hya⟩ ⟨c12.symm, ha_2.symm⟩
  obtain ⟨m, t', hym, hmt, htB, hmB⟩ := first_hit (fun z => z ∈ P u v) hyB hR2 (mem_end1 hS huv)
  have ht2 : t' = φ v := by
    by_contra h
    exact hmB (nbr_int hS huv htB hmt.2.2.2.1 h hmt.1.symm)
  rw [ht2] at hmt
  have hmy := rsymm (fun a b h => ⟨⟨h.1.1.symm, h.1.2.2.2.1, h.1.2.2.2.2, h.1.2.1, h.1.2.2.1⟩,
    h.2.2, h.2.1⟩) hym
  obtain ⟨Lm, hMn, hMc, hM1, hM2⟩ := rtg_track _
    (fun a b h => ⟨⟨h.1.1.symm, h.1.2.2.2.1, h.1.2.2.2.2, h.1.2.1, h.1.2.2.1⟩, h.2.2, h.2.1⟩)
    (fun a h => h.1.1.ne rfl) hmy
  have hMB : ∀ z ∈ Lm, z ∉ P u v ∧ z ≠ φ w := by
    intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
    by_cases hi' : i + 1 < Lm.length
    · have := List.isChain_iff_getElem.mp hMc i hi'
      exact ⟨this.2.1, this.1.2.2.1⟩
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hM2
      have : Lm[i] = y := by rw [← Option.some_inj.mp hM2]; congr 1; omega
      rw [this]; exact ⟨hyB, hya⟩
  have hD1 : 1 ≤ D.length := by
    rcases D with _ | ⟨z, D⟩
    · simp at hD0
    · simp
  have hycX : s(y, φ u) ∉ X := nonX1 y (φ u) hyB hya
  have hcwB : c ≠ φ w := fun h => haB (h ▸ hcB.1)
  have hcol2 : col (φ w) ≠ col (φ v) := (hcol _ _ hj2).symm
  rcases zmod2_or (a := col c) hcol2 with hcc | hcc
  · 
    have hq1 : ((φ v :: Lm) ++ D).head? = some (φ v) := rfl
    have hq2 : ((φ v :: Lm) ++ D).getLast? = some d := last_app hDl
    refine hnoC H col hcol X hno ((φ v :: Lm) ++ D) ?_ ?_ hq1 hq2 ?_ ?_ hcwB.symm hj2.symm hdc
      (by rw [Sym2.eq_swap]; exact ha2) hdcX hcc.symm (by simp; omega)
    · rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h => (hMB _ h).1 (mem_end1 hS huv), hMn⟩, hDn, ?_⟩
      intro a ha b hb hab; subst hab
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (hDB _ hb).2 rfl
      · exact (hMB _ ha).1 (hDB _ hb).1
    · refine chain_app ?_ hDc (last_app (l₁ := [φ v]) hM2) hD0 ⟨hcy.symm, hycX⟩
      exact chain_app (l₁ := [φ v]) (List.isChain_singleton _)
        (hMc.imp (fun a b h => ⟨h.1.1, nonX2 a b h.2.1 h.2.2⟩)) rfl hM1
        ⟨hmt.1.symm, by rw [Sym2.eq_swap]; exact nonX1 m (φ v) hmB hmt.2.2.1⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact ha_2 h
        · exact (hMB _ h).2 rfl
      · exact haB (hDB _ h).1
    · intro h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact hcB.2 h
        · exact (hMB _ h).1 hcB.1
      · exact hcD h
  · 
    have hq1 : (La ++ D).head? = some (φ w) := head_app hL1
    have hq2 : (La ++ D).getLast? = some d := last_app hDl
    refine hnoC H col hcol X hno (La ++ D) ?_ ?_ hq1 hq2 ?_ ?_ hcB.2.symm hj2 hdc ha2 hdcX
      hcc.symm ?_
    · rw [List.nodup_append]
      exact ⟨hLn, hDn, fun a ha b hb hab => hLB _ ha (hab ▸ (hDB _ hb).1)⟩
    · exact chain_app (hLc.imp (fun a b h => ⟨h.1.1, nonX2 a b h.2.1 h.2.2⟩)) hDc hL2 hD0
        ⟨hcy.symm, hycX⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact hLB _ h (mem_end1 hS huv)
      · exact (hDB _ h).2 rfl
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact hLB _ h hcB.1
      · exact hcD h
    · have : 1 ≤ La.length := by
        rcases La with _ | ⟨z, La⟩
        · simp at hL1
        · simp
      simp; omega
theorem len2 {α : Type*} {q : List α} {x y : α} (h1 : q.head? = some x) (h2 : q.getLast? = some y)
    (hxy : x ≠ y) : 2 ≤ q.length := by
  rcases q with _ | ⟨a, _ | ⟨b, q⟩⟩
  · simp at h1
  · simp at h1 h2; exact absurd (h1.symm.trans h2) hxy
  · simp
theorem same_case {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {u v : W} (huv : J.Adj u v) {i k : ℕ} (hik : i < k) (hk : k < (P u v).length)
    (hcov : ∀ e ∈ X, ∃ j, ∃ hj : j < (P u v).length, i ≤ j ∧ j ≤ k ∧ (P u v)[j] ∈ e)
    (hA1 : ∃ a, s((P u v)[i]'(by omega), a) ∈ X ∧
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ a)
    (hA2 : ∃ a, s((P u v)[k], a) ∈ X ∧
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ a)
    (hcc : col ((P u v)[i]'(by omega)) = col (P u v)[k])
    (hdis : ∃ e₁ ∈ X, ∃ e₂ ∈ X, ∀ z, z ∈ e₁ → z ∉ e₂) : False := by
  classical
  have nd := nodupP hS huv
  have hlen := lenP hS huv
  have c12 : (P u v)[i]'(by omega) ≠ (P u v)[k] := fun h => by
    have := (nd.getElem_inj_iff).mp h; omega
  let Ci : U → Prop := fun z => ∃ j, ∃ hj : j < (P u v).length, i < j ∧ j < k ∧ (P u v)[j] = z
  have noent : ∀ y z, H.Adj y z → Ci z →
      Ci y ∨ y = (P u v)[i]'(by omega) ∨ y = (P u v)[k] := by
    rintro y z hyz ⟨j, hj, hij, hjk, rfl⟩
    obtain ⟨j', hj', -, rfl⟩ := inner_nbr hS huv (j := j) (by omega) (by omega) hyz.symm
    have : j' + 1 = j ∨ j' = j + 1 := by
      rcases adj_consec hS huv hyz (i := j') (k := j) hj' hj rfl rfl with h | h <;> omega
    by_cases h1 : j' = i
    · right; left; subst h1; rfl
    by_cases h2 : j' = k
    · right; right; subst h2; rfl
    left; exact ⟨j', hj', by omega, by omega, rfl⟩
  have notC : ∀ z, z ≠ (P u v)[i]'(by omega) → z ≠ (P u v)[k] → ¬ Ci z →
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ z := by
    intro z h1 h2 h3 j hj hij hjk he
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · exact h1 he.symm
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
    · exact h2 he.symm
    exact h3 ⟨j, hj, hij', hjk', he⟩
  have conn12 : ∀ x y, x ≠ (P u v)[i]'(by omega) ∧ x ≠ (P u v)[k] →
      y ≠ (P u v)[i]'(by omega) ∧ y ≠ (P u v)[k] → ¬ Ci x → ¬ Ci y →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ (P u v)[i]'(by omega) ∧
        a ≠ (P u v)[k] ∧ b ≠ (P u v)[i]'(by omega) ∧ b ≠ (P u v)[k]) x y := by
    intro x y hx hy hcx hcy
    by_contra hxy
    obtain ⟨u', v', huv'', i', j', k', hij, hjk, hk', hi', hk'', hj'⟩ :=
      SPGT.S58.subdiv_sep J hJ H φ P hS _ _ x y hx hy hxy
    rcases hj' with hj' | hj'
    · exact hcx (between hS huv hik hk huv'' hij hjk hk' hi' hk'' hj')
    · exact hcy (between hS huv hik hk huv'' hij hjk hk' hi' hk'' hj')
  obtain ⟨a1, ha1X, ha1C⟩ := hA1
  obtain ⟨a2, ha2X, ha2C⟩ := hA2
  have uniq : ∀ x y, s((P u v)[i]'(by omega), x) ∈ X →
      (∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ x) →
      s((P u v)[k], y) ∈ X → (∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ y) →
      x = y := by
    intro x y hx hxC hy hyC
    by_contra hxy
    have hx1 : x ≠ (P u v)[i]'(by omega) := fun h => hxC i (by omega) le_rfl hik.le h.symm
    have hx2 : x ≠ (P u v)[k] := fun h => hxC k hk hik.le le_rfl h.symm
    have hy1 : y ≠ (P u v)[i]'(by omega) := fun h => hyC i (by omega) le_rfl hik.le h.symm
    have hy2 : y ≠ (P u v)[k] := fun h => hyC k hk hik.le le_rfl h.symm
    have hcx : ¬ Ci x := by rintro ⟨j, hj, h1, h2, h3⟩; exact hxC j hj h1.le h2.le h3
    have hcy : ¬ Ci y := by rintro ⟨j, hj, h1, h2, h3⟩; exact hyC j hj h1.le h2.le h3
    have hr := conn12 x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hcx hcy
    obtain ⟨hr', -⟩ := restrict_fwd (fun z => ¬ Ci z)
      (fun a b h ha hb => (noent a b h.1 hb).elim ha (fun h' => h'.elim h.2.1 h.2.2.1)) hcx hr
    have hnX : ∀ a b, a ≠ (P u v)[i]'(by omega) → a ≠ (P u v)[k] → b ≠ (P u v)[i]'(by omega) →
        b ≠ (P u v)[k] → ¬ Ci a → ¬ Ci b → s(a, b) ∉ X := by
      intro a b h1 h2 h3 h4 h5 h6 hab
      obtain ⟨j, hj, hij, hjk, hm⟩ := hcov _ hab
      rcases Sym2.mem_iff.mp hm with h | h
      · exact notC a h1 h2 h5 j hj hij hjk h
      · exact notC b h3 h4 h6 j hj hij hjk h
    have hr2 := rmono (S := fun a b => (H.Adj a b ∧ s(a, b) ∉ X) ∧ a ≠ (P u v)[i]'(by omega) ∧
        a ≠ (P u v)[k] ∧ b ≠ (P u v)[i]'(by omega) ∧ b ≠ (P u v)[k])
      (fun a b h => ⟨⟨h.1.1, hnX a b h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.2.1 h.2.2⟩,
        h.1.2⟩) hr'
    obtain ⟨q, hqn, hqc, hq1, hq2⟩ := rtg_track _
      (fun a b h => ⟨⟨h.1.1.symm, by rw [Sym2.eq_swap]; exact h.1.2⟩, h.2.2.2.1, h.2.2.2.2,
        h.2.1, h.2.2.1⟩) (fun a h => h.1.1.ne rfl) hr2
    have hqm := chain_mem (Q := fun z => z ≠ (P u v)[i]'(by omega) ∧ z ≠ (P u v)[k])
      (fun a b h => ⟨h.2.1, h.2.2.1⟩) q hqc hq2 ⟨hy1, hy2⟩
    exact hnoC H col hcol X hno q hqn (hqc.imp (fun a b h => h.1)) hq1 hq2
      (fun h => (hqm _ h).1 rfl) (fun h => (hqm _ h).2 rfl) c12 (hX hx) (hX hy).symm hx
      (by rw [Sym2.eq_swap]; exact hy) hcc (len2 hq1 hq2 hxy)
  obtain rfl : a1 = a2 := uniq a1 a2 ha1X ha1C ha2X ha2C
  have hi0 : i = 0 := by
    by_contra h0
    obtain ⟨j', hj', hjj, he⟩ := inner_nbr hS huv (j := i) (by omega) (by omega) (hX ha1X)
    rcases hjj with h | h
    · have hadj2 : H.Adj (P u v)[k] (P u v)[j'] := he ▸ hX ha2X
      rcases adj_consec hS huv hadj2 hk hj' rfl rfl with h' | h' <;> omega
    · exact ha1C j' hj' (by omega) (by omega) he
  have hkn : k = (P u v).length - 1 := by
    by_contra h0
    obtain ⟨j', hj', hjj, he⟩ := inner_nbr hS huv (j := k) (by omega) (by omega) (hX ha2X)
    rcases hjj with h | h
    · exact ha1C j' hj' (by omega) (by omega) he
    · have hadj2 : H.Adj ((P u v)[i]'(by omega)) (P u v)[j'] := he ▸ hX ha1X
      rcases adj_consec hS huv hadj2 (by omega) hj' rfl rfl with h' | h' <;> omega
  subst hi0 hkn
  have aB : a1 ∉ P u v := by
    intro h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
    exact ha1C j hj (by omega) (by omega) he
  rw [get0 hS huv] at ha1X hcc c12 uniq
  rw [getn hS huv] at ha2X hcc c12 uniq
  have hrange : a1 ∈ Set.range φ := by
    by_contra hr
    rcases hS.2.2.2.1 a1 with h | ⟨w', x', hwx, hm⟩
    · exact hr h
    have m1 := nbr_on hS hwx hm hr (hX ha1X).symm
    have m2 := nbr_on hS hwx hm hr (hX ha2X).symm
    have hs := same_branch hS huv hwx c12 (mem_end0 hS huv) (mem_end1 hS huv) m1 m2
    exact aB ((mem_same hS huv hs a1).mp hm)
  obtain ⟨w, rfl⟩ := hrange
  have hXa : ∀ e ∈ X, e ∈ trackEdges (P u v) ∨ e = s(φ u, φ w) ∨ e = s(φ v, φ w) := by
    intro e he
    obtain ⟨j, hj, -, -, hm⟩ := hcov e he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hm
    have hadj : H.Adj (P u v)[j] y := hX he
    by_cases hj0 : 0 < j ∧ j + 1 < (P u v).length
    · exact Or.inl (int_edge hS huv hj0.1 hj0.2 hadj)
    by_cases hyB : y ∈ P u v
    · obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hyB
      exact Or.inl (in_edge hS huv hj hj' hadj)
    have hyC : ∀ j (hj : j < (P u v).length), 0 ≤ j → j ≤ (P u v).length - 1 → (P u v)[j] ≠ y :=
      fun j hj _ _ h => hyB (h ▸ List.getElem_mem _)
    rcases (not_and_or.mp hj0) with h | h
    · have e0 : (P u v)[j] = φ u := by rw [← get0 hS huv]; congr 1; omega
      rw [e0] at he ⊢
      right; left; rw [uniq y (φ w) he hyC ha2X ha1C]
    · have e0 : (P u v)[j] = φ v := by rw [← getn hS huv]; congr 1; omega
      rw [e0] at he ⊢
      right; right; rw [← uniq (φ w) y ha1X ha1C he hyC]
  have hexB : ∃ j, ∃ hj : j + 1 < (P u v).length, s((P u v)[j], (P u v)[j + 1]) ∈ X := by
    obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hdis
    have key : ∀ e ∈ X, e ∉ trackEdges (P u v) → φ w ∈ e := by
      intro e he hne
      rcases hXa e he with h | h | h
      · exact absurd h hne
      · rw [h]; exact Sym2.mem_mk_right _ _
      · rw [h]; exact Sym2.mem_mk_right _ _
    by_cases h1 : e₁ ∈ trackEdges (P u v)
    · obtain ⟨j, hj, rfl⟩ := (mem_tel _ _).mp h1; exact ⟨j, hj, he₁⟩
    by_cases h2 : e₂ ∈ trackEdges (P u v)
    · obtain ⟨j, hj, rfl⟩ := (mem_tel _ _).mp h2; exact ⟨j, hj, he₂⟩
    exact absurd (key e₂ he₂ h2) (hd _ (key e₁ he₁ h1))
  obtain ⟨hj1, hj1X⟩ := Nat.find_spec hexB
  have hmin : ∀ j < Nat.find hexB, ∀ hj : j + 1 < (P u v).length,
      s((P u v)[j], (P u v)[j + 1]) ∉ X := fun j hj hj' hx => Nat.find_min hexB hj ⟨hj', hx⟩
  generalize Nat.find hexB = j1 at hj1 hj1X hmin
  have hadj1 : H.Adj (φ u) (φ w) := hX ha1X
  have hadj2 : H.Adj (φ v) (φ w) := hX ha2X
  have hl3 : 3 ≤ (P u v).length := by
    by_contra h
    have := List.isChain_iff_getElem.mp (chainP hS huv) 0 (by omega)
    have e1 : (P u v)[0 + 1] = φ v := by rw [← getn hS huv]; congr 1; omega
    rw [get0 hS huv, e1] at this
    exact hcol _ _ this hcc
  have hchain := List.isChain_iff_getElem.mp (chainP hS huv)
  by_cases hA : j1 + 2 < (P u v).length
  · refine final_same J hJ H φ P hS col hcol X hno huv hadj1 hadj2 ha2X aB hXa
      ((P u v).take (j1 + 1)) ((P u v)[j1 + 1]) ((P u v)[j1]) ((List.take_sublist _ _).nodup nd)
      ?_ ?_ ?_ ?_ (hchain j1 hj1) hj1X ?_ ⟨List.getElem_mem _, ?_⟩
    · intro h
      obtain ⟨t, ht, he⟩ := List.mem_take_iff_getElem.mp h
      have := (nd.getElem_inj_iff).mp he; omega
    · rw [List.isChain_iff_getElem]
      intro t ht
      simp only [List.length_take] at ht
      simp only [List.getElem_take]
      exact ⟨hchain t (by omega), hmin t (by omega) (by omega)⟩
    · rw [List.head?_take, if_neg (by omega), List.head?_eq_getElem?, headP hS huv]
    · simp [List.getLast?_take]
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := List.mem_take_iff_getElem.mp hz
      refine ⟨List.getElem_mem _, fun h => ?_⟩
      rw [← getn hS huv] at h
      have := (nd.getElem_inj_iff).mp h; omega
    · intro h
      rw [← getn hS huv] at h
      have := (nd.getElem_inj_iff).mp h; omega
  · have hj1e : j1 + 2 = (P u v).length := by omega
    have hvu := huv.symm
    have hrev := revP hS huv
    have e1 : (P u v)[j1 + 1] = φ v := by rw [← getn hS huv]; congr 1; omega
    refine final_same J hJ H φ P hS col hcol X hno hvu hadj2 hadj1 ha1X
      (by rw [hrev, List.mem_reverse]; exact aB) ?_ [φ v] ((P u v)[j1]) (φ v)
      (List.nodup_singleton _) ?_ (List.isChain_singleton _) rfl rfl
      (by rw [← e1]; exact (hchain j1 hj1).symm) (by rw [← e1, Sym2.eq_swap]; exact hj1X)
      ?_ ⟨by rw [hrev, List.mem_reverse]; exact List.getElem_mem _, ?_⟩
    · intro e he
      rcases hXa e he with h | h | h
      · exact Or.inl ((tracks_same hS huv (Sym2.eq_swap) e).mpr h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · intro h
      rw [List.mem_singleton, ← e1] at h
      have := (nd.getElem_inj_iff).mp h; omega
    · intro z hz
      rw [List.mem_singleton] at hz; subst hz
      exact ⟨mem_end0 hS hvu, fun h => huv.ne (hS.1 h).symm⟩
    · intro h
      rw [← get0 hS huv] at h
      have := (nd.getElem_inj_iff).mp h; omega
theorem no56' {U : Type*} [DecidableEq U] (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {c c' : U} (hcc : col c ≠ col c') (p : List U) (hp : IsTrack H p)
    (hXp : ∀ t (ht : t + 1 < p.length), s(p[t], p[t + 1]) ∈ X →
      c ∈ s(p[t], p[t + 1]) ∨ c' ∈ s(p[t], p[t + 1]))
    {a b x : U} (h0 : p.head? = some a) (ha : s(c, a) ∈ X)
    (h1 : p[1]? = some c) (h2 : p[2]? = some b) (hb : s(c, b) ∉ X) (hbc : b ≠ c')
    (hl : p.getLast? = some c')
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
  have hne3 : p.length - 1 ≠ 2 := by
    intro h
    have : p[p.length - 1] = p[2] := by congr 1
    rw [el, e2] at this; exact hbc this.symm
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
  rcases hXp i (by omega) hhX with hc | hc <;> rcases Sym2.mem_iff.mp hc with hc | hc
  · rw [← e1, inj] at hc; subst hc; rw [e1, e2] at hhX; exact hb hhX
  · rw [← e1, inj] at hc; omega
  · rw [← el, inj] at hc; omega
  · rw [← el, inj] at hc; omega
theorem rtg_lift {α : Type*} {S : Set α} {R : α → α → Prop} {R' : S → S → Prop}
    (hR : ∀ (a b : S), R a.1 b.1 → R' a b) {x y : α}
    (h : Relation.ReflTransGen (fun a b => R a b ∧ a ∈ S ∧ b ∈ S) x y) (hx : x ∈ S) :
    ∀ hy : y ∈ S, Relation.ReflTransGen R' ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => intro hy; exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => intro hy; exact (ih hbc.2.1).tail (hR ⟨b, hbc.2.1⟩ ⟨c, hy⟩ hbc.1)
theorem avoid_int {α : Type*} {R : α → α → Prop} (T : α → Prop) (d : α)
    (hsym : ∀ a b, R a b → R b a) (hent : ∀ a b, R a b → ¬ T a → T b → a = d) {x : α}
    (hx : ¬ T x) : ∀ y, Relation.ReflTransGen R x y →
      (¬ T y ∧ Relation.ReflTransGen (fun a b => R a b ∧ ¬ T a ∧ ¬ T b) x y) ∨
      (T y ∧ Relation.ReflTransGen (fun a b => R a b ∧ ¬ T a ∧ ¬ T b) x d) := by
  intro y h
  induction h with
  | refl => exact Or.inl ⟨hx, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hb, ih⟩ | ⟨hb, ih⟩
    · by_cases hc : T c
      · exact Or.inr ⟨hc, by rw [← hent b c hbc hb hc]; exact ih⟩
      · exact Or.inl ⟨hc, ih.tail ⟨hbc, hb, hc⟩⟩
    · by_cases hc : T c
      · exact Or.inr ⟨hc, ih⟩
      · exact Or.inl ⟨hc, by rw [hent c b (hsym _ _ hbc) hc hb]; exact ih⟩
theorem diff_key {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {u v : W} (huv : J.Adj u v) {i k : ℕ} (hik : i < k) (hk : k < (P u v).length)
    (hcov : ∀ e ∈ X, ∃ j, ∃ hj : j < (P u v).length, i ≤ j ∧ j ≤ k ∧ (P u v)[j] ∈ e)
    (hA1 : ∃ a, s((P u v)[i]'(by omega), a) ∈ X ∧
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ a)
    (hA2 : ∃ a, s((P u v)[k], a) ∈ X ∧
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ a)
    (hcc : col ((P u v)[i]'(by omega)) ≠ col (P u v)[k]) :
    (∀ y, H.Adj ((P u v)[i]'(by omega)) y → y ∉ P u v → s((P u v)[i]'(by omega), y) ∈ X) ∧
    (∀ y, H.Adj (P u v)[k] y → y ∉ P u v → s((P u v)[k], y) ∈ X) := by
  classical
  have nd := nodupP hS huv
  have hlen := lenP hS huv
  obtain ⟨c1, hc1⟩ : ∃ c, (P u v)[i]'(by omega) = c := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, (P u v)[k] = c := ⟨_, rfl⟩
  rw [hc1] at hA1 hcc ⊢
  rw [hc2] at hA2 hcc ⊢
  have c12 : c1 ≠ c2 := fun h => by
    rw [← hc1, ← hc2] at h
    have := (nd.getElem_inj_iff).mp h; omega
  let Ci : U → Prop := fun z => ∃ j, ∃ hj : j < (P u v).length, i < j ∧ j < k ∧ (P u v)[j] = z
  have noent : ∀ y z, H.Adj y z → Ci z → Ci y ∨ y = c1 ∨ y = c2 := by
    rintro y z hyz ⟨j, hj, hij, hjk, rfl⟩
    obtain ⟨j', hj', -, rfl⟩ := inner_nbr hS huv (j := j) (by omega) (by omega) hyz.symm
    have : j' + 1 = j ∨ j' = j + 1 := by
      rcases adj_consec hS huv hyz (i := j') (k := j) hj' hj rfl rfl with h | h <;> omega
    by_cases h1 : j' = i
    · right; left; subst h1; exact hc1
    by_cases h2 : j' = k
    · right; right; subst h2; exact hc2
    left; exact ⟨j', hj', by omega, by omega, rfl⟩
  have notC : ∀ z, z ≠ c1 → z ≠ c2 → ¬ Ci z →
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ z := by
    intro z h1 h2 h3 j hj hij hjk he
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · exact h1 (he.symm.trans hc1)
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
    · exact h2 (he.symm.trans hc2)
    exact h3 ⟨j, hj, hij', hjk', he⟩
  have conn12 : ∀ x y, x ≠ c1 ∧ x ≠ c2 → y ≠ c1 ∧ y ≠ c2 → ¬ Ci x → ¬ Ci y →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ c1 ∧ a ≠ c2 ∧ b ≠ c1 ∧ b ≠ c2) x y := by
    intro x y hx hy hcx hcy
    by_contra hxy
    obtain ⟨u', v', huv'', i', j', k', hij, hjk, hk', hi', hk'', hj'⟩ :=
      SPGT.S58.subdiv_sep J hJ H φ P hS _ _ x y hx hy hxy
    rw [← hc1] at hi'; rw [← hc2] at hk''
    rcases hj' with hj' | hj'
    · exact hcx (between hS huv hik hk huv'' hij hjk hk' hi' hk'' hj')
    · exact hcy (between hS huv hik hk huv'' hij hjk hk' hi' hk'' hj')
  have xedge : ∀ a b, ¬ Ci a → ¬ Ci b → s(a, b) ∈ X → c1 ∈ s(a, b) ∨ c2 ∈ s(a, b) := by
    intro a b ha hb hab
    by_contra hn; push Not at hn
    obtain ⟨j, hj, hij, hjk, hm⟩ := hcov _ hab
    rcases Sym2.mem_iff.mp hm with h | h
    · exact notC a (fun e => hn.1 (e ▸ Sym2.mem_mk_left _ _)) (fun e => hn.2 (e ▸ Sym2.mem_mk_left _ _))
        ha j hj hij hjk h
    · exact notC b (fun e => hn.1 (e ▸ Sym2.mem_mk_right _ _))
        (fun e => hn.2 (e ▸ Sym2.mem_mk_right _ _)) hb j hj hij hjk h
  obtain ⟨a1, ha1X, ha1C⟩ := hA1
  obtain ⟨a2, ha2X, ha2C⟩ := hA2
  have hCi : ∀ z, (∀ j (hj : j < (P u v).length), i ≤ j → j ≤ k → (P u v)[j] ≠ z) → ¬ Ci z := by
    rintro z hz ⟨j, hj, h1, h2, h3⟩; exact hz j hj h1.le h2.le h3
  have hc1C : ¬ Ci c1 := by
    rintro ⟨j, hj, h1, h2, h3⟩
    rw [← hc1] at h3; have := (nd.getElem_inj_iff).mp h3; omega
  have hc2C : ¬ Ci c2 := by
    rintro ⟨j, hj, h1, h2, h3⟩
    rw [← hc2] at h3; have := (nd.getElem_inj_iff).mp h3; omega
  have a1c1 : a1 ≠ c1 := fun h => ha1C i (by omega) le_rfl hik.le (hc1.trans h.symm)
  have a1c2 : a1 ≠ c2 := fun h => ha1C k hk hik.le le_rfl (hc2.trans h.symm)
  have a2c1 : a2 ≠ c1 := fun h => ha2C i (by omega) le_rfl hik.le (hc1.trans h.symm)
  have a2c2 : a2 ≠ c2 := fun h => ha2C k hk hik.le le_rfl (hc2.trans h.symm)
  have notB : ∀ y, y ∉ P u v → ¬ Ci y ∧ y ≠ c1 ∧ y ≠ c2 := by
    intro y hy
    refine ⟨by rintro ⟨j, hj, _, _, h⟩; exact hy (h ▸ List.getElem_mem _), fun h => hy ?_, fun h => hy ?_⟩
    · rw [h, ← hc1]; exact List.getElem_mem _
    · rw [h, ← hc2]; exact List.getElem_mem _
  by_contra hneg
  rw [not_and_or] at hneg
  let S : Set U := {z | ¬ Ci z}
  let H' : SimpleGraph S := (H.deleteEdges {s(c1, c2)}).induce S
  have adj' : ∀ a b : S, H'.Adj a b ↔ H.Adj a.1 b.1 ∧ s(a.1, b.1) ≠ s(c1, c2) := by
    intro a b; simp [H', SimpleGraph.deleteEdges_adj]
  let c1' : S := ⟨c1, hc1C⟩
  let c2' : S := ⟨c2, hc2C⟩
  have ne12 : ∀ a b : U, a ≠ c1 → a ≠ c2 → s(a, b) ≠ s(c1, c2) := by
    intro a b h1 h2 h
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h1 h, h2 h]
  have ne12c : ∀ c : U, c = c1 ∨ c = c2 → ∀ a b, a ≠ c → b ≠ c → s(a, b) ≠ s(c1, c2) := by
    intro c hc a b ha hb e
    rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hc with rfl | rfl
    exacts [ha e1, hb e2, hb e2, ha e1]
  have hne : c1' ≠ c2' := fun h => c12 (congrArg Subtype.val h)
  have hnadj : ¬ H'.Adj c1' c2' := fun h => ((adj' _ _).mp h).2 rfl
  let A1 : Set S := {x | H'.Adj c1' x ∧ s(c1, x.1) ∈ X}
  let B1 : Set S := {x | H'.Adj c1' x ∧ s(c1, x.1) ∉ X}
  let A2 : Set S := {x | H'.Adj c2' x ∧ s(c2, x.1) ∈ X}
  let B2 : Set S := {x | H'.Adj c2' x ∧ s(c2, x.1) ∉ X}
  have ha1S : ¬ Ci a1 := hCi a1 ha1C
  have ha2S : ¬ Ci a2 := hCi a2 ha2C
  have hA1' : (⟨a1, ha1S⟩ : S) ∈ A1 :=
    ⟨(adj' _ _).mpr ⟨hX ha1X, fun h => by
      rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
      exacts [a1c2 h, c12 h]⟩, ha1X⟩
  have hA2' : (⟨a2, ha2S⟩ : S) ∈ A2 :=
    ⟨(adj' _ _).mpr ⟨hX ha2X, fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, h'⟩
      exacts [c12 h.symm, a2c1 h']⟩, ha2X⟩
  have hBn : B1.Nonempty ∨ B2.Nonempty := by
    rcases hneg with h | h
    · push Not at h
      obtain ⟨y, hy, hyB, hyX⟩ := h
      obtain ⟨n1, n2, n3⟩ := notB y hyB
      exact Or.inl ⟨⟨y, n1⟩, (adj' _ _).mpr ⟨hy, fun h => by
        rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
        exacts [n3 h, c12 h]⟩, hyX⟩
    · push Not at h
      obtain ⟨y, hy, hyB, hyX⟩ := h
      obtain ⟨n1, n2, n3⟩ := notB y hyB
      exact Or.inr ⟨⟨y, n1⟩, (adj' _ _).mpr ⟨hy, fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, h'⟩
        exacts [c12 h.symm, n2 h']⟩, hyX⟩
  have hconn : (H'.induce ({c1', c2'} : Set S)ᶜ).Connected := by
    refine conn_of_rtg H' c1' c2' ⟨a1, ha1S⟩
      ⟨fun h => a1c1 (congrArg Subtype.val h), fun h => a1c2 (congrArg Subtype.val h)⟩ ?_
    intro x y hx hy
    have hx' : x.1 ≠ c1 ∧ x.1 ≠ c2 :=
      ⟨fun h => hx.1 (Subtype.ext h), fun h => hx.2 (Subtype.ext h)⟩
    have hy' : y.1 ≠ c1 ∧ y.1 ≠ c2 :=
      ⟨fun h => hy.1 (Subtype.ext h), fun h => hy.2 (Subtype.ext h)⟩
    have r := conn12 x.1 y.1 hx' hy' x.2 y.2
    obtain ⟨r', -⟩ := restrict_fwd (fun z => ¬ Ci z)
      (fun a b h ha hb => (noent a b h.1 hb).elim ha (fun h' => h'.elim h.2.1 h.2.2.1)) x.2 r
    have := rtg_lift (S := S) (R' := fun a b : S => H'.Adj a b ∧ a ≠ c1' ∧ a ≠ c2' ∧ b ≠ c1' ∧ b ≠ c2')
      (fun a b h => ⟨(adj' a b).mpr ⟨h.1, ne12 _ _ h.2.1 h.2.2.1⟩,
        fun e => h.2.1 (congrArg Subtype.val e), fun e => h.2.2.1 (congrArg Subtype.val e),
        fun e => h.2.2.2.1 (congrArg Subtype.val e), fun e => h.2.2.2.2 (congrArg Subtype.val e)⟩)
      r' x.2 y.2
    exact this
  have hloc : ∀ (c d : S), c.1 = c1 ∨ c.1 = c2 → (d.1 = c1 ∨ d.1 = c2) → c.1 ≠ d.1 →
      ∀ a : S, H'.Adj c a → (H'.induce ({c, a} : Set S)ᶜ).Connected := by
    intro c d hc hd hcd a hca
    have hca' := (adj' _ _).mp hca
    have had : a ≠ d := by
      intro h; subst h
      apply hca'.2
      rcases hc with h1 | h1 <;> rcases hd with h2 | h2
      · exact absurd (h1.trans h2.symm) hcd
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) hcd
    refine conn_of_rtg H' c a d ⟨fun h => hcd (congrArg Subtype.val h).symm, fun h => had h.symm⟩ ?_
    intro x y hx hy
    have hx' : x.1 ≠ c.1 ∧ x.1 ≠ a.1 :=
      ⟨fun h => hx.1 (Subtype.ext h), fun h => hx.2 (Subtype.ext h)⟩
    have hy' : y.1 ≠ c.1 ∧ y.1 ≠ a.1 :=
      ⟨fun h => hy.1 (Subtype.ext h), fun h => hy.2 (Subtype.ext h)⟩
    have r := conn2 J hJ H φ P hS hca'.1 x.1 y.1 hx' hy'
    rcases avoid_int Ci d.1 (fun a b h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩)
      (fun a' b' h ha hb => by
        rcases noent a' b' h.1 hb with h' | h' | h'
        · exact absurd h' ha
        · rcases hc with hc | hc
          · exact absurd (h'.trans hc.symm) h.2.1
          · rcases hd with hd | hd
            · exact h'.trans hd.symm
            · exact absurd (hc.trans hd.symm) hcd
        · rcases hc with hc | hc
          · rcases hd with hd | hd
            · exact absurd (hc.trans hd.symm) hcd
            · exact h'.trans hd.symm
          · exact absurd (h'.trans hc.symm) h.2.1) x.2 y.1 r with ⟨-, r'⟩ | ⟨h, -⟩
    · exact rtg_lift (S := S) (R' := fun a' b' : S => H'.Adj a' b' ∧ a' ≠ c ∧ a' ≠ a ∧ b' ≠ c ∧ b' ≠ a)
        (fun a' b' h => ⟨(adj' a' b').mpr ⟨h.1, ne12c c.1 hc a' b' h.2.1 h.2.2.2.1⟩,
          fun e => h.2.1 (congrArg Subtype.val e), fun e => h.2.2.1 (congrArg Subtype.val e),
          fun e => h.2.2.2.1 (congrArg Subtype.val e), fun e => h.2.2.2.2 (congrArg Subtype.val e)⟩)
        r' x.2 y.2
    · exact absurd h y.2
  have hcov' : ¬ ∃ z : S, (∀ a ∈ A1, z = c1' ∨ z = a) ∧ (∀ a ∈ A2, z = c2' ∨ z = a) := by
    rintro ⟨z, hz1, hz2⟩
    rcases hz1 _ hA1' with h1 | h1 <;> rcases hz2 _ hA2' with h2 | h2
    · exact hne (h1.symm.trans h2)
    · exact hnadj (by have := hA2'.1; rw [← h2, h1] at this; exact this.symm)
    · exact hnadj (by have := hA1'.1; rw [← h1, h2] at this; exact this)
    · have e : a1 = a2 := congrArg Subtype.val (h1.symm.trans h2)
      exact zmod2_three (hcol _ _ (hX ha1X)) (by rw [e]; exact (hcol _ _ (hX ha2X)).symm) hcc
  have mapT : ∀ p : List S, IsTrack H' p → IsTrack H (p.map Subtype.val) := by
    intro p hp
    refine ⟨fun h => hp.1 (List.map_eq_nil_iff.mp h), hp.2.1.map Subtype.val_injective, ?_⟩
    rw [List.isChain_map]
    exact hp.2.2.imp (fun a b h => ((adj' a b).mp h).1)
  have hXp : ∀ p : List S, ∀ t (ht : t + 1 < (p.map Subtype.val).length),
      s((p.map Subtype.val)[t], (p.map Subtype.val)[t + 1]) ∈ X →
      c1 ∈ s((p.map Subtype.val)[t], (p.map Subtype.val)[t + 1]) ∨
      c2 ∈ s((p.map Subtype.val)[t], (p.map Subtype.val)[t + 1]) := by
    intro p t ht hx
    simp only [List.getElem_map] at hx ⊢
    exact xedge _ _ (p[t]'(by simp at ht; omega)).2 (p[t + 1]'(by simp at ht; omega)).2 hx
  rcases SPGT.S58.lemma_5_6 H' c1' c2' hne hnadj hconn A1 B1 A2 B2
      (fun x => ⟨fun h => (em (s(c1, x.1) ∈ X)).elim (fun hx => Or.inl ⟨h, hx⟩)
        (fun hx => Or.inr ⟨h, hx⟩), fun h => h.elim (·.1) (·.1)⟩)
      (Set.disjoint_left.mpr (fun x h1 h2 => h2.2 h1.2))
      (fun x => ⟨fun h => (em (s(c2, x.1) ∈ X)).elim (fun hx => Or.inl ⟨h, hx⟩)
        (fun hx => Or.inr ⟨h, hx⟩), fun h => h.elim (·.1) (·.1)⟩)
      (Set.disjoint_left.mpr (fun x h1 h2 => h2.2 h1.2))
      ⟨_, hA1'⟩ ⟨_, hA2'⟩ hBn
      (fun a ha => hloc c1' c2' (Or.inl rfl) (Or.inr rfl) c12 a ha.1)
      (fun a ha => hloc c2' c1' (Or.inr rfl) (Or.inl rfl) c12.symm a ha.1) hcov' with
    ⟨p, hp, a, b, x, h0, ha, h1, h2, hb, hl, hx, hxA⟩ |
      ⟨p, hp, a, b, x, h0, ha, h1, h2, hb, hl, hx, hxA⟩
  · exact no56' H col hcol X hno hcc (p.map Subtype.val) (mapT p hp) (hXp p)
      (a := a.1) (b := b.1) (x := x.1)
      (by rw [List.head?_map, h0]; rfl) ha.2 (by rw [List.getElem?_map, h1]; rfl)
      (by rw [List.getElem?_map, h2]; rfl) hb.2
      (fun e => ((adj' _ _).mp hb.1).2 (by rw [e]))
      (by rw [List.getLast?_map, hl]; rfl)
      (by rw [List.length_map, List.getElem?_map, hx]; rfl) hxA.2
  · exact no56' H col hcol X hno hcc.symm (p.map Subtype.val) (mapT p hp)
      (fun t ht hx => (hXp p t ht hx).symm)
      (a := a.1) (b := b.1) (x := x.1)
      (by rw [List.head?_map, h0]; rfl) ha.2 (by rw [List.getElem?_map, h1]; rfl)
      (by rw [List.getElem?_map, h2]; rfl) hb.2
      (fun e => ((adj' _ _).mp hb.1).2 (by rw [e]; exact Sym2.eq_swap))
      (by rw [List.getLast?_map, hl]; rfl)
      (by rw [List.length_map, List.getElem?_map, hx]; rfl) hxA.2
theorem star2 {U : Type*} (H : SimpleGraph U) (col : U → ZMod 2)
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
theorem diff_out {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    {u v : W} (huv : J.Adj u v) {i k : ℕ} (hik : i < k) (hk : k < (P u v).length)
    (hcov : ∀ e ∈ X, ∃ j, ∃ hj : j < (P u v).length, i ≤ j ∧ j ≤ k ∧ (P u v)[j] ∈ e)
    (hcc : col ((P u v)[i]'(by omega)) ≠ col (P u v)[k])
    (K1 : ∀ y, H.Adj ((P u v)[i]'(by omega)) y → y ∉ P u v → s((P u v)[i]'(by omega), y) ∈ X)
    (K2 : ∀ y, H.Adj (P u v)[k] y → y ∉ P u v → s((P u v)[k], y) ∈ X) :
    (∃ u v, J.Adj u v ∧ X ⊆ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ X \ trackEdges (P u v) = H.incidenceSet (φ u) \ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ Odd ((P u v).length - 1) ∧
      X \ trackEdges (P u v) = (H.incidenceSet (φ u) ∪ H.incidenceSet (φ v)) \ trackEdges (P u v)) := by
  have hlen := lenP hS huv
  have Xclass : ∀ e ∈ X, e ∈ trackEdges (P u v) ∨ (P u v)[i]'(by omega) ∈ e ∨ (P u v)[k] ∈ e := by
    intro e he
    obtain ⟨j, hj, hij, hjk, hm⟩ := hcov e he
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · exact Or.inr (Or.inl hm)
    rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
    · exact Or.inr (Or.inr hm)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hm
    exact Or.inl (int_edge hS huv (by omega) (by omega) (hX he))
  have inB : ∀ j (hj : j < (P u v).length) (e : Sym2 U), (P u v)[j] ∈ e → e ∈ H.edgeSet →
      0 < j → j + 1 < (P u v).length → e ∈ trackEdges (P u v) := by
    intro j hj e hm he h0 h1
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hm
    exact int_edge hS huv h0 h1 he
  have toX : ∀ j (hj : j < (P u v).length),
      (∀ y, H.Adj (P u v)[j] y → y ∉ P u v → s((P u v)[j], y) ∈ X) →
      ∀ e, e ∈ H.incidenceSet (P u v)[j] → e ∉ trackEdges (P u v) → e ∈ X := by
    rintro j hj K e ⟨he, hm⟩ hnB
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hm
    refine K y he (fun hy => hnB ?_)
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hy
    exact in_edge hS huv hj hj' he
  have tsw : ∀ e, e ∈ trackEdges (P v u) ↔ e ∈ trackEdges (P u v) :=
    fun e => tracks_same hS huv Sym2.eq_swap e
  rcases Nat.eq_zero_or_pos i with hi0 | hi0 <;> by_cases hkn : k + 1 = (P u v).length
  · subst hi0
    have e0 := get0 hS huv
    have en : (P u v)[k] = φ v := by rw [← getn hS huv]; congr 1; omega
    refine Or.inr (Or.inr ⟨u, v, huv, ?_, ?_⟩)
    · rw [show (P u v).length - 1 = k by omega]
      rcases Nat.even_or_odd k with h | h
      · exfalso; apply hcc
        rw [col_chain H col hcol _ (chainP hS huv) k hk, (ZMod.natCast_eq_zero_iff_even).mpr h,
          add_zero]
      · exact h
    · ext e; constructor
      · rintro ⟨he, hnB⟩
        refine ⟨?_, hnB⟩
        rcases Xclass e he with h | h | h
        · exact absurd h hnB
        · exact Or.inl ⟨hX he, by rw [← e0]; exact h⟩
        · exact Or.inr ⟨hX he, by rw [← en]; exact h⟩
      · rintro ⟨h | h, hnB⟩
        · exact ⟨toX 0 (by omega) K1 e (by rw [e0]; exact h) hnB, hnB⟩
        · exact ⟨toX k hk K2 e (by rw [en]; exact h) hnB, hnB⟩
  · subst hi0
    have e0 := get0 hS huv
    refine Or.inr (Or.inl ⟨u, v, huv, ?_⟩)
    ext e; constructor
    · rintro ⟨he, hnB⟩
      refine ⟨?_, hnB⟩
      rcases Xclass e he with h | h | h
      · exact absurd h hnB
      · exact ⟨hX he, by rw [← e0]; exact h⟩
      · exact absurd (inB k hk e h (hX he) (by omega) (by omega)) hnB
    · rintro ⟨h, hnB⟩
      exact ⟨toX 0 (by omega) K1 e (by rw [e0]; exact h) hnB, hnB⟩
  · have en : (P u v)[k] = φ v := by rw [← getn hS huv]; congr 1; omega
    refine Or.inr (Or.inl ⟨v, u, huv.symm, ?_⟩)
    ext e; constructor
    · rintro ⟨he, hnB⟩
      refine ⟨?_, hnB⟩
      have hnB' : e ∉ trackEdges (P u v) := fun h => hnB ((tsw e).mpr h)
      rcases Xclass e he with h | h | h
      · exact absurd h hnB'
      · exact absurd (inB i (by omega) e h (hX he) hi0 (by omega)) hnB'
      · exact ⟨hX he, by rw [← en]; exact h⟩
    · rintro ⟨h, hnB⟩
      have hnB' : e ∉ trackEdges (P u v) := fun h => hnB ((tsw e).mpr h)
      exact ⟨toX k hk K2 e (by rw [en]; exact h) hnB', hnB⟩
  · refine Or.inl ⟨u, v, huv, fun e he => ?_⟩
    rcases Xclass e he with h | h | h
    · exact h
    · exact inB i (by omega) e h (hX he) hi0 (by omega)
    · exact inB k hk e h (hX he) (by omega) (by omega)
theorem main2 {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (hB : ∃ u v, J.Adj u v ∧ ∀ e ∈ X, ∃ z ∈ e, z ∈ P u v) :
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
  obtain ⟨u, v, huv, hBX⟩ := hB
  by_cases hdis : ∃ e₁ ∈ X, ∃ e₂ ∈ X, ∀ z, z ∈ e₁ → z ∉ e₂
  swap
  · obtain ⟨c, hc⟩ := star2 H col hcol X hX hdis (φ u)
    rcases claim1 hS hdeg X hX c hc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hlen := lenP hS huv
  let Cov : ℕ → ℕ → Prop := fun i k =>
    ∀ e ∈ X, ∃ j, ∃ hj : j < (P u v).length, i ≤ j ∧ j ≤ k ∧ (P u v)[j] ∈ e
  have hex : ∃ d, ∃ i, i + d < (P u v).length ∧ Cov i (i + d) := by
    refine ⟨(P u v).length - 1, 0, by omega, fun e he => ?_⟩
    obtain ⟨z, hz, hzB⟩ := hBX e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzB
    exact ⟨j, hj, Nat.zero_le _, by omega, hz⟩
  obtain ⟨i, hid, hcov⟩ := Nat.find_spec hex
  have hmin : ∀ d' < Nat.find hex, ∀ i, i + d' < (P u v).length → ¬ Cov i (i + d') :=
    fun d' h i h1 h2 => Nat.find_min hex h ⟨i, h1, h2⟩
  generalize Nat.find hex = d at hid hcov hmin
  have hd : 1 ≤ d := by
    by_contra h0
    have h0 : d = 0 := by omega
    subst h0
    obtain ⟨e₁, he₁, e₂, he₂, hd⟩ := hdis
    obtain ⟨j, hj, h1, h2, hm1⟩ := hcov e₁ he₁
    obtain ⟨j', hj', h1', h2', hm2⟩ := hcov e₂ he₂
    have : j = j' := by omega
    subst this
    exact hd _ hm1 hm2
  have hA1 : ∃ a, s((P u v)[i]'(by omega), a) ∈ X ∧
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ i + d → (P u v)[j] ≠ a := by
    have hm := hmin (d - 1) (by omega) (i + 1) (by omega)
    rw [show i + 1 + (d - 1) = i + d by omega] at hm
    obtain ⟨e, he, hne⟩ : ∃ e ∈ X, ∀ j (hj : j < (P u v).length), i + 1 ≤ j → j ≤ i + d →
        (P u v)[j] ∉ e := by
      by_contra hc; push Not at hc; exact hm hc
    obtain ⟨j, hj, h1, h2, hm1⟩ := hcov e he
    have hji : j = i := by
      by_contra hne'; exact hne j hj (by omega) h2 hm1
    subst hji
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hm1
    refine ⟨a, he, fun j' hj' h1' h2' he' => ?_⟩
    rcases Nat.eq_or_lt_of_le h1' with rfl | hlt
    · have hadj : H.Adj _ _ := hX he
      exact hadj.ne he'
    · exact hne j' hj' hlt h2' (he' ▸ Sym2.mem_mk_right _ _)
  have hA2 : ∃ a, s((P u v)[i + d], a) ∈ X ∧
      ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ i + d → (P u v)[j] ≠ a := by
    have hm := hmin (d - 1) (by omega) i (by omega)
    obtain ⟨e, he, hne⟩ : ∃ e ∈ X, ∀ j (hj : j < (P u v).length), i ≤ j → j ≤ i + (d - 1) →
        (P u v)[j] ∉ e := by
      by_contra hc; push Not at hc; exact hm hc
    obtain ⟨j, hj, h1, h2, hm1⟩ := hcov e he
    have hji : j = i + d := by
      by_contra hne'; exact hne j hj h1 (by omega) hm1
    subst hji
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hm1
    refine ⟨a, he, fun j' hj' h1' h2' he' => ?_⟩
    rcases Nat.eq_or_lt_of_le h2' with rfl | hlt
    · have hadj : H.Adj _ _ := hX he
      exact hadj.ne he'
    · exact hne j' hj' h1' (by omega) (he' ▸ Sym2.mem_mk_right _ _)
  by_cases hcc : col ((P u v)[i]'(by omega)) = col (P u v)[i + d]
  · exact (same_case J hJ H φ P hS col hcol X hX hno huv (by omega) hid hcov hA1 hA2 hcc hdis).elim
  · obtain ⟨K1, K2⟩ := diff_key J hJ H φ P hS col hcol X hX hno huv (by omega) hid hcov hA1 hA2 hcc
    rcases diff_out J H φ P hS col hcol X hX huv (by omega) hid hcov hcc K1 K2 with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
end S58rB
open StrongPerfectGraph.LineGraph SPGT in
theorem solution {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (hB : ∃ u v, J.Adj u v ∧ ∀ e ∈ X, ∃ z ∈ e, z ∈ P u v) :
    (∀ w, (H.incidenceSet (φ w) \ X).Subsingleton) ∨
    (∃ b, X ⊆ H.incidenceSet (φ b)) ∨
    (∃ u v, J.Adj u v ∧ X ⊆ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ X \ trackEdges (P u v) = H.incidenceSet (φ u) \ trackEdges (P u v)) ∨
    (∃ u v, J.Adj u v ∧ Odd ((P u v).length - 1) ∧
      X \ trackEdges (P u v) = (H.incidenceSet (φ u) ∪ H.incidenceSet (φ v)) \ trackEdges (P u v)) ∨
    (∃ c₁ c₂, col c₁ ≠ col c₂ ∧ ¬ (∃ u v, J.Adj u v ∧ c₁ ∈ P u v ∧ c₂ ∈ P u v) ∧
      X = H.incidenceSet c₁ ∪ H.incidenceSet c₂) :=
  S58rB.main2 J hJ H φ P hS col hcol X hX hno hB
