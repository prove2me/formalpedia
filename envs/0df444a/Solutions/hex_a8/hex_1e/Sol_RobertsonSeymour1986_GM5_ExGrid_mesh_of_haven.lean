-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.mesh_of_haven
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:38:04.909497+00:00
-- url     : https://prove2.me/submissions/d9bf4d64-417f-4d2a-80ed-109bf0e99c0e

import Mathlib
import Definitions.hex_54.hex_1c.Def_DvorakNorin2018_HavenCloudConfiguration
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
import Theorems.hex_62.hex_7d.Thm_Menger_menger_set
import Theorems.hex_12.hex_58.Thm_RobertsonSeymour1986_GM5_ExGrid_trim_linkage
import Theorems.hex_a7.hex_0c.Thm_RobertsonSeymour1986_GM5_ExGrid_sep_meets_chain

open Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace ExGrid_mesh_aux
open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid StableMSR.Recovery.Havens

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Closed (G : SimpleGraph V) (W D : Finset V) : Prop :=
  ∀ x ∈ D, ∀ y, G.Adj x y → y ∉ W → y ∈ D

theorem mem_nbhd {C : Finset V} {x : V} : x ∈ nbhd G C ↔ x ∉ C ∧ ∃ y ∈ C, G.Adj x y := by
  unfold nbhd; simp

theorem closed_nbhd (C : Finset V) : Closed G (nbhd G C) C := by
  intro x hx y hxy hy
  by_contra hyc
  exact hy (mem_nbhd.2 ⟨hyc, x, hx, hxy.symm⟩)

theorem walk_closed {W D : Finset V} (hD : Closed G W D) :
    ∀ {u x : V} (q : G.Walk u x), u ∈ D → (∀ z ∈ q.support, z ∉ W) → x ∈ D
  | _, _, .nil, hu, _ => hu
  | _, _, .cons h q, hu, hq =>
      walk_closed hD q (hD _ hu _ h (hq _ (by simp))) (fun z hz => hq z (by simp [hz]))

theorem reach_nbhd {W D : Finset V} (hD : Closed G W D) :
    ∀ {u x : V} (q : G.Walk u x), u ∈ D → (∀ z ∈ q.support, z ≠ x → z ∉ W) →
      x ∈ D ∨ x ∈ nbhd G D
  | _, _, .nil, hu, _ => Or.inl hu
  | u, x, .cons (v := v) h q, hu, hq => by
      by_cases hvx : v = x
      · subst hvx
        by_cases hv : v ∈ D
        · exact Or.inl hv
        · exact Or.inr (mem_nbhd.2 ⟨hv, u, hu, h.symm⟩)
      · have hvD : v ∈ D := hD _ hu _ h (hq v (by simp) hvx)
        exact reach_nbhd hD q hvD (fun z hz hzx => hq z (by simp [hz]) hzx)

theorem reach_induce {A : Set V} :
    ∀ {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ A),
      (G.induce A).Reachable ⟨x, hp x p.start_mem_support⟩ ⟨y, hp y p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | u, _, .cons (v := v) h q, hp => by
      have h1 : (G.induce A).Adj ⟨u, hp u (by simp)⟩ ⟨v, hp v (by simp)⟩ := by simpa using h
      exact h1.reachable.trans (reach_induce q (fun z hz => hp z (by simp [hz])))

theorem conn_induce {A : Finset V} (h : ConnectedSet G A) : (G.induce (A : Set V)).Connected := by
  obtain ⟨⟨a, ha⟩, hc⟩ := h
  haveI : Nonempty (A : Set V) := ⟨⟨a, ha⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hc x hx y hy
  exact reach_induce p (fun z hz => by simpa using hp z hz)

theorem conn_hub {A B : Finset V} (hAB : A ⊆ B) (hA : ConnectedSet G A)
    (hB : ∀ x ∈ B, ∃ y ∈ A, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ B) : ConnectedSet G B := by
  obtain ⟨hne, hc⟩ := hA
  refine ⟨hne.mono hAB, fun x hx x' hx' => ?_⟩
  obtain ⟨y, hy, p, hp⟩ := hB x hx
  obtain ⟨y', hy', p', hp'⟩ := hB x' hx'
  obtain ⟨q, hq⟩ := hc y hy y' hy'
  refine ⟨p.append (q.append p'.reverse), fun z hz => ?_⟩
  simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with hz | hz | hz
  · exact hp z hz
  · exact hAB (hq z hz)
  · exact hp' z hz

theorem chain_walk : ∀ (l : List V), List.IsChain G.Adj l → ∀ x ∈ l, ∀ y ∈ l,
    ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ l
  | [], _, x, hx, _, _ => absurd hx (by simp)
  | [a], _, x, hx, y, hy => by
      simp at hx hy; subst hx; subst hy; exact ⟨.nil, by simp⟩
  | a :: b :: t, hc, x, hx, y, hy => by
      rw [List.isChain_cons_cons] at hc
      obtain ⟨hab, hc'⟩ := hc
      have IH := chain_walk (b :: t) hc'
      have ha : ∀ y ∈ b :: t, ∃ p : G.Walk a y, ∀ z ∈ p.support, z ∈ a :: b :: t := by
        intro y hy
        obtain ⟨p, hp⟩ := IH b (by simp) y hy
        refine ⟨.cons hab p, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · simp
        · exact List.mem_cons_of_mem _ (hp z hz)
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · exact ⟨.nil, by simp⟩
      · exact ha y hy'
      · obtain ⟨p, hp⟩ := ha x hx'
        exact ⟨p.reverse, fun z hz => hp z (by simpa using hz)⟩
      · obtain ⟨p, hp⟩ := IH x hx' y hy'
        exact ⟨p, fun z hz => List.mem_cons_of_mem _ (hp z hz)⟩

theorem chain_conn (l : List V) (hl : l ≠ []) (hc : List.IsChain G.Adj l) :
    ConnectedSet G l.toFinset := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
  refine ⟨⟨a, by simpa using ha⟩, fun x hx y hy => ?_⟩
  obtain ⟨p, hp⟩ := chain_walk l hc x (by simpa using hx) y (by simpa using hy)
  exact ⟨p, fun z hz => by simpa using hp z hz⟩

theorem walk_meets_sep {U S T W : Finset V} (hW : Menger.IsABSep G U S T W) {a b : V}
    (q : G.Walk a b) (ha : a ∈ S) (hb : b ∈ T) (hU : ∀ z ∈ q.support, z ∈ U) :
    ∃ w ∈ W, w ∈ q.support := by
  refine sep_meets_chain G U S T W hW q.support q.support_ne_nil q.isChain_adj_support hU
    ⟨a, ?_, ha⟩ ⟨b, ?_, hb⟩
  · rw [SimpleGraph.Walk.support_eq_cons]; rfl
  · rw [List.getLast?_eq_getLast q.support_ne_nil, SimpleGraph.Walk.getLast_support]

/-! ### Haven lemmas -/

section haven
variable {K : ℕ} {β : Finset V → Finset V}

theorem hv_closed (hβ : Haven G K β) {W : Finset V} (hW : W.card < K) : Closed G W (β W) :=
  (hβ.flap W hW).closed

theorem hv_conn (hβ : Haven G K β) {W : Finset V} (hW : W.card < K) : ConnectedSet G (β W) :=
  (hβ.flap W hW).connected

theorem hv_avoid (hβ : Haven G K β) {W : Finset V} (hW : W.card < K) {x : V} (hx : x ∈ β W) :
    x ∉ W := fun h => Finset.disjoint_left.1 (hβ.flap W hW).avoids h hx

theorem hv_mono (hβ : Haven G K β) {W W' : Finset V} (hWW : W ⊆ W') (hW' : W'.card < K) :
    β W' ⊆ β W := by
  have hW : W.card < K := lt_of_le_of_lt (Finset.card_le_card hWW) hW'
  have hu : ∃ u ∈ β W', u ∈ β W := by
    rcases hβ.touch W' W hW' hW with ⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩
    · exact ⟨v, hv1, hv2⟩
    · exact ⟨x, hx, hv_closed hβ hW y hy x hxy.symm (fun h => hv_avoid hβ hW' hx (hWW h))⟩
  obtain ⟨u, hu1, hu2⟩ := hu
  intro z hz
  obtain ⟨q, hq⟩ := (hv_conn hβ hW').2 u hu1 z hz
  exact walk_closed (hv_closed hβ hW) q hu2 (fun w hw h => hv_avoid hβ hW' (hq w hw) (hWW h))

theorem hv_nbhd_sub (hβ : Haven G K β) {W : Finset V} (hW : W.card < K) :
    nbhd G (β W) ⊆ W := by
  intro x hx
  obtain ⟨hxC, y, hy, hxy⟩ := mem_nbhd.1 hx
  by_contra h
  exact hxC (hv_closed hβ hW y hy x hxy.symm h)

theorem hv_normalize (hβ : Haven G K β) {W : Finset V} (hW : W.card < K) :
    β (nbhd G (β W)) = β W := by
  have hsub := hv_nbhd_sub hβ hW
  have hN : (nbhd G (β W)).card < K := lt_of_le_of_lt (Finset.card_le_card hsub) hW
  have h1 : β W ⊆ β (nbhd G (β W)) := hv_mono hβ hsub hW
  apply Finset.Subset.antisymm _ h1
  obtain ⟨c, hc⟩ := (hv_conn hβ hW).1
  intro x hx
  obtain ⟨q, hq⟩ := (hv_conn hβ hN).2 c (h1 hc) x hx
  exact walk_closed (closed_nbhd (β W)) q hc (fun z hz => hv_avoid hβ hN (hq z hz))

end haven

theorem nbhd_ne_of_ssubset {C D : Finset V} (hC : ConnectedSet G C) (hDC : D ⊆ C)
    (hD : D.Nonempty) {x : V} (hx : x ∈ C) (hxD : x ∉ D) : ∃ y ∈ nbhd G D, y ∈ C := by
  obtain ⟨d, hd⟩ := hD
  obtain ⟨q, hq⟩ := hC.2 d (hDC hd) x hx
  by_contra h
  push Not at h
  exact hxD (walk_closed (closed_nbhd D) q hd (fun z hz hzN => h z hzN (hq z hz)))


/-! ### List lemmas -/

theorem mem_cases : ∀ (p : List V) (u : V), u ∈ p →
    p.head? = some u ∨ p.getLast? = some u ∨ u ∈ ExGrid.inner p
  | [], _, hu => absurd hu (by simp)
  | a :: t, u, hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · left; rfl
      · right
        have ht : t ≠ [] := List.ne_nil_of_mem hu
        rw [← List.dropLast_append_getLast ht] at hu
        rcases List.mem_append.1 hu with h | h
        · right; simpa [ExGrid.inner] using h
        · left
          simp only [List.mem_singleton] at h
          subst h
          rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons ht]

theorem cpath_abpath {C S T : Finset V} {p : List V} (hp : IsCPath G C S T p) :
    Menger.IsABPath G (C ∪ S ∪ T) S T p := by
  obtain ⟨⟨hne, hnd, hch⟩, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := hp
  refine ⟨hne, hnd, hch, fun v hv => ?_, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩⟩
  rcases mem_cases p v hv with h | h | h
  · rw [ha] at h; cases h; simp [haS]
  · rw [hb] at h; cases h; simp [hbT]
  · simp [hin v h]

theorem lsame {L : List (List V)} (hL : L.Pairwise (fun p q => ∀ v ∈ p, v ∉ q)) :
    ∀ p ∈ L, ∀ q ∈ L, ∀ v ∈ p, v ∈ q → p = q := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    intro p hp q hq v hvp hvq
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd hvq (hL.1 q hq' v hvp)
    · exact absurd hvp (hL.1 p hp' v hvq)
    · exact ih hL.2 p hp' q hq' v hvp hvq

theorem linkage_nodup {C S T : Finset V} {L : List (List V)} (hL : IsLinkage G C S T L) :
    L.Nodup := by
  have := hL.2.imp_of_mem (S := fun p q => p ≠ q) (by
    intro p q hp _ hpq heq
    subst heq
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p (hL.1 p hp).1.1
    exact hpq x hx hx)
  exact this

theorem linkage_reverse {C S T : Finset V} {L : List (List V)} (h : IsLinkage G C S T L) :
    IsLinkage G C T S (L.map List.reverse) := by
  refine ⟨?_, ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨⟨hne, hnd, hch⟩, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := h.1 p hp
    refine ⟨⟨by simpa using hne, List.nodup_reverse.2 hnd, ?_⟩, ⟨b, by simpa using hb, hbT⟩,
      ⟨a, by simpa using ha, haS⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact hch.imp (fun x y hxy => hxy.symm)
    · intro v hv
      apply hin
      simp only [ExGrid.inner, List.tail_reverse, List.dropLast_reverse, List.mem_reverse] at hv
      simpa [ExGrid.inner, List.tail_dropLast] using hv
  · rw [List.pairwise_map]
    exact h.2.imp (fun hpq v hv hv' => hpq v (by simpa using hv) (by simpa using hv'))

theorem getElem_mem_inner : ∀ (p : List V) (j : ℕ) (h0 : 0 < j) (hj : j + 1 < p.length),
    p[j] ∈ ExGrid.inner p
  | [], _, _, hj => absurd hj (by simp)
  | a :: t, j + 1, _, hj => by
      have hjt : j < t.length := by simp at hj; omega
      show t[j]'hjt ∈ t.dropLast
      have hl : j < t.dropLast.length := by simp at hj ⊢; omega
      have := List.getElem_mem (l := t.dropLast) hl
      rwa [List.getElem_dropLast] at this

theorem conn_singleton (v : V) : ConnectedSet G {v} :=
  ⟨⟨v, by simp⟩, fun x hx y hy => by
    simp at hx hy; subst hx; subst hy; exact ⟨.nil, by simp⟩⟩

/-! ### Model invariant -/

structure ModelInv (G : SimpleGraph V) (C : Finset V) (R : List (Finset V)) : Prop where
  conn : ∀ A ∈ R, ConnectedSet G A
  disj : R.Pairwise (fun A B => Disjoint A B)
  avoidC : ∀ A ∈ R, Disjoint A C
  chain : R.IsChain (fun A B => ∃ x ∈ A, ∃ y ∈ B, G.Adj x y)
  one : ∀ A ∈ R, (A ∩ nbhd G C).card ≤ 1
  cover : ∀ x ∈ nbhd G C, ∃ A ∈ R, x ∈ A

structure Good (G : SimpleGraph V) (β : Finset V → Finset V) (h : ℕ) (C : Finset V)
    (R : List (Finset V)) : Prop where
  card_le : (nbhd G C).card ≤ h
  ne : (nbhd G C).Nonempty
  fix : β (nbhd G C) = C
  model : ModelInv G C R

section steps
variable {K : ℕ} {β : Finset V → Finset V} {h k : ℕ}

theorem base (hβ : Haven G K β) (hK : 2 ≤ K) (hh : 1 ≤ h) : ∃ C R, Good G β h C R := by
  have h0 : (∅ : Finset V).card < K := by simp; omega
  obtain ⟨v, hv⟩ := (hv_conn hβ h0).1
  have h1 : ({v} : Finset V).card < K := by simp; omega
  have hsub : nbhd G (β {v}) ⊆ {v} := hv_nbhd_sub hβ h1
  have hvC0 : v ∉ β {v} := fun hc => hv_avoid hβ h1 hc (Finset.mem_singleton_self v)
  obtain ⟨y, hy, -⟩ := nbhd_ne_of_ssubset (hv_conn hβ h0)
    (hv_mono hβ (Finset.empty_subset _) h1) (hv_conn hβ h1).1 hv hvC0
  have heq : nbhd G (β {v}) = {v} := by
    rcases Finset.subset_singleton_iff.1 hsub with h | h
    · rw [h] at hy; simp at hy
    · exact h
  refine ⟨β {v}, [{v}], ⟨by rw [heq]; simp; omega, ⟨y, hy⟩, ?_, ?_⟩⟩
  · exact hv_normalize hβ h1
  · refine ⟨?_, List.pairwise_singleton _ _, ?_, List.isChain_singleton _, ?_, ?_⟩
    · intro A hA; simp at hA; subst hA; exact conn_singleton v
    · intro A hA; simp at hA; subst hA; exact Finset.disjoint_singleton_left.2 hvC0
    · intro A hA; simp at hA; subst hA
      exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    · intro x hx; rw [heq] at hx; exact ⟨{v}, by simp, hx⟩

theorem trim_front {X : Finset V} (hX : X.Nonempty) : ∀ R : List (Finset V),
    (∀ x ∈ X, ∃ A ∈ R, x ∈ A) → ∃ A0 rest, (A0 :: rest) <:+ R ∧ (A0 ∩ X).Nonempty ∧
      ∀ x ∈ X, ∃ A ∈ A0 :: rest, x ∈ A
  | [], hc => by
      obtain ⟨x, hx⟩ := hX
      obtain ⟨A, hA, _⟩ := hc x hx
      simp at hA
  | A :: R0, hc => by
      by_cases hA : (A ∩ X).Nonempty
      · exact ⟨A, R0, List.suffix_refl _, hA, hc⟩
      · obtain ⟨A0, rest, hs, hne, hc'⟩ := trim_front hX R0 (by
          intro x hx
          obtain ⟨B, hB, hxB⟩ := hc x hx
          rcases List.mem_cons.1 hB with rfl | hB
          · exact absurd ⟨x, Finset.mem_inter.2 ⟨hxB, hx⟩⟩ hA
          · exact ⟨B, hB, hxB⟩)
        exact ⟨A0, rest, hs.trans (List.suffix_cons _ _), hne, hc'⟩

theorem growth (hβ : Haven G K β) (hhK : h < K) {C : Finset V} {R : List (Finset V)}
    (hg : Good G β h C R) (hlt : (nbhd G C).card < h) :
    ∃ C' R', Good G β h C' R' ∧ C'.card < C.card := by
  have hXK : (nbhd G C).card < K := by omega
  have hfix : β (nbhd G C) = C := hg.fix
  obtain ⟨A0, rest, hsuf, ⟨x, hx⟩, hcov⟩ := trim_front hg.ne R hg.model.cover
  have hxX : x ∈ nbhd G C := (Finset.mem_inter.1 hx).2
  obtain ⟨-, v, hvC, hxv⟩ := mem_nbhd.1 hxX
  have hWK : (insert v (nbhd G C)).card < K := by
    have := Finset.card_insert_le v (nbhd G C); omega
  have hC'C : β (insert v (nbhd G C)) ⊆ C := by
    have := hv_mono hβ (Finset.subset_insert v (nbhd G C)) hWK; rwa [hfix] at this
  have hvC' : v ∉ β (insert v (nbhd G C)) := fun hc => hv_avoid hβ hWK hc (Finset.mem_insert_self _ _)
  have hN' : nbhd G (β (insert v (nbhd G C))) ⊆ insert v (nbhd G C) := hv_nbhd_sub hβ hWK
  have hCconn : ConnectedSet G C := by have := hv_conn hβ hXK; rwa [hfix] at this
  obtain ⟨y, hy, -⟩ := nbhd_ne_of_ssubset hCconn hC'C (hv_conn hβ hWK).1 hvC hvC'
  have hvR : ∀ B ∈ A0 :: rest, v ∉ B := fun B hB hvB =>
    Finset.disjoint_left.1 (hg.model.avoidC B (hsuf.subset hB)) hvB hvC
  refine ⟨β (insert v (nbhd G C)), {v} :: A0 :: rest,
    ⟨?_, ⟨y, hy⟩, hv_normalize hβ hWK, ?_⟩, Finset.card_lt_card ⟨hC'C, fun hc => hvC' (hc hvC)⟩⟩
  · exact le_trans (Finset.card_le_card hN')
      (by have := Finset.card_insert_le v (nbhd G C); omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hB'
      · exact conn_singleton v
      · exact hg.model.conn B (hsuf.subset hB')
    · rw [List.pairwise_cons]
      exact ⟨fun B hB => Finset.disjoint_singleton_left.2 (hvR B hB),
        hg.model.disj.sublist hsuf.sublist⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hB'
      · exact Finset.disjoint_singleton_left.2 hvC'
      · exact Finset.disjoint_of_subset_right hC'C (hg.model.avoidC B (hsuf.subset hB'))
    · rw [List.isChain_cons_cons]
      exact ⟨⟨v, by simp, x, (Finset.mem_inter.1 hx).1, hxv.symm⟩, hg.model.chain.suffix hsuf⟩
    · intro B hB
      rcases List.mem_cons.1 hB with rfl | hB'
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      · calc (B ∩ nbhd G (β (insert v (nbhd G C)))).card ≤ (B ∩ nbhd G C).card := by
              apply Finset.card_le_card
              intro u hu
              obtain ⟨huB, huN⟩ := Finset.mem_inter.1 hu
              refine Finset.mem_inter.2 ⟨huB, ?_⟩
              rcases Finset.mem_insert.1 (hN' huN) with rfl | h'
              · exact absurd huB (hvR _ hB')
              · exact h'
          _ ≤ 1 := hg.model.one B (hsuf.subset hB')
    · intro u hu
      rcases Finset.mem_insert.1 (hN' hu) with rfl | h'
      · exact ⟨{u}, by simp, by simp⟩
      · obtain ⟨B, hB, huB⟩ := hcov u h'
        exact ⟨B, List.mem_cons_of_mem _ hB, huB⟩

end steps

/-! ### Prefixes of paths up to the separator -/

def fidx (W : Finset V) (p : List V) : ℕ := p.findIdx (fun u => decide (u ∈ W))

def pre (W : Finset V) (p : List V) : List V := p.take (fidx W p + 1)

section pre
variable {C Y T W : Finset V} {p : List V} {w a : V}

theorem head_getElem (ha : p.head? = some a) (h : 0 < p.length) : p[0] = a := by
  cases p with
  | nil => simp at h
  | cons b t => simpa using ha

theorem fidx_lt (hw : w ∈ p) (hwW : w ∈ W) : fidx W p < p.length :=
  List.findIdx_lt_length_of_exists ⟨w, hw, by simpa using hwW⟩

theorem fidx_mem (hw : w ∈ p) (hwW : w ∈ W) : p[fidx W p]'(fidx_lt hw hwW) ∈ W := by
  have := List.findIdx_getElem (p := fun u => decide (u ∈ W)) (xs := p) (w := fidx_lt hw hwW)
  simp only [decide_eq_true_eq] at this
  convert this using 2
  unfold fidx; congr

theorem fidx_before {i : ℕ} (hi : i < fidx W p) (hil : i < p.length) : p[i] ∉ W := by
  have := List.not_of_lt_findIdx (p := fun u => decide (u ∈ W)) (xs := p) hi
  simp only [decide_eq_false_iff_not] at this
  exact this

/-- The hypotheses used for all prefix facts. -/
structure PreHyp (G : SimpleGraph V) (C Y T W : Finset V) (p : List V) (w a : V) : Prop where
  cp : IsCPath G C Y T p
  yC : ∀ y ∈ Y, y ∉ C
  tC : ∀ t ∈ T, t ∉ C
  hw : w ∈ p
  wW : w ∈ W
  wC : w ∈ C
  uniq : ∀ u ∈ p, u ∈ W → u = w
  ha : p.head? = some a

theorem PreHyp.fidx_eq (H : PreHyp G C Y T W p w a) :
    p[fidx W p]'(fidx_lt H.hw H.wW) = w :=
  H.uniq _ (List.getElem_mem _) (fidx_mem H.hw H.wW)

theorem PreHyp.aY (H : PreHyp G C Y T W p w a) : a ∈ Y := by
  obtain ⟨a', ha', haY⟩ := H.cp.2.1
  rw [H.ha] at ha'; cases ha'; exact haY

theorem PreHyp.len_pos (H : PreHyp G C Y T W p w a) : 0 < p.length :=
  List.length_pos_of_mem H.hw

theorem PreHyp.fidx_pos (H : PreHyp G C Y T W p w a) : 0 < fidx W p := by
  rcases Nat.eq_zero_or_pos (fidx W p) with h0 | h0
  · exfalso
    have h1 := H.fidx_eq
    have h2 := head_getElem H.ha H.len_pos
    simp only [h0] at h1
    rw [h2] at h1
    exact H.yC a H.aY (h1 ▸ H.wC)
  · exact h0

theorem PreHyp.fidx_succ_lt (H : PreHyp G C Y T W p w a) : fidx W p + 1 < p.length := by
  have hlt := fidx_lt H.hw H.wW
  by_contra hc
  have heq : fidx W p = p.length - 1 := by omega
  obtain ⟨b, hb, hbT⟩ := H.cp.2.2.1
  rw [List.getLast?_eq_getElem?] at hb
  have hb' : p[p.length - 1]'(by omega) = b := by
    rw [List.getElem?_eq_getElem (by omega)] at hb; exact Option.some.inj hb
  have h1 := H.fidx_eq
  simp only [heq] at h1
  rw [hb'] at h1
  exact H.tC b hbT (h1 ▸ H.wC)

theorem PreHyp.elem_cases (H : PreHyp G C Y T W p w a) {j : ℕ} (hj : j + 1 < p.length) :
    p[j] = a ∨ p[j] ∈ C := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · left; subst h0; exact head_getElem H.ha H.len_pos
  · right; exact H.cp.2.2.2 _ (getElem_mem_inner p j h0 hj)

theorem PreHyp.a_mem (H : PreHyp G C Y T W p w a) : a ∈ pre W p := by
  rw [pre, List.mem_take_iff_getElem]
  exact ⟨0, by have := H.len_pos; omega, head_getElem H.ha H.len_pos⟩

theorem PreHyp.w_mem (H : PreHyp G C Y T W p w a) : w ∈ pre W p := by
  rw [pre, List.mem_take_iff_getElem]
  exact ⟨fidx W p, by have := fidx_lt H.hw H.wW; omega, H.fidx_eq⟩

theorem pre_sub {u : V} (hu : u ∈ pre W p) : u ∈ p := List.mem_of_mem_take hu

theorem PreHyp.cases (H : PreHyp G C Y T W p w a) {u : V} (hu : u ∈ pre W p) :
    u = a ∨ u ∈ C := by
  rw [pre, List.mem_take_iff_getElem] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  have := H.fidx_succ_lt
  exact H.elem_cases (by omega)

theorem PreHyp.walk (H : PreHyp G C Y T W p w a) {u : V} (hu : u ∈ pre W p) :
    ∃ q : G.Walk u a, ∀ z ∈ q.support, z ∈ pre W p :=
  chain_walk _ (H.cp.1.2.2.take _) u hu a H.a_mem

theorem PreHyp.walk_avoid (H : PreHyp G C Y T W p w a) {u : V} (hu : u ∈ pre W p)
    (huw : u ≠ w) : ∃ q : G.Walk u a, ∀ z ∈ q.support, z = a ∨ (z ∈ C ∧ z ∉ W) := by
  have hpos := H.fidx_pos
  have hsl := H.fidx_succ_lt
  have hu' : u ∈ p.take (fidx W p) := by
    rw [pre, List.mem_take_iff_getElem] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    rw [List.mem_take_iff_getElem]
    refine ⟨j, ?_, rfl⟩
    have : j ≠ fidx W p := by
      intro hjn
      apply huw
      have := H.fidx_eq
      simp only [← hjn] at this
      exact this
    have : j < fidx W p + 1 := lt_of_lt_of_le hj (min_le_left _ _)
    omega
  have ha' : a ∈ p.take (fidx W p) := by
    rw [List.mem_take_iff_getElem]
    exact ⟨0, by omega, head_getElem H.ha H.len_pos⟩
  obtain ⟨q, hq⟩ := chain_walk _ (H.cp.1.2.2.take _) u hu' a ha'
  refine ⟨q, fun z hz => ?_⟩
  have hz := hq z hz
  rw [List.mem_take_iff_getElem] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  have hi1 : i < fidx W p := lt_of_lt_of_le hi (min_le_left _ _)
  rcases H.elem_cases (j := i) (by omega) with h | h
  · left; exact h
  · right; exact ⟨h, fidx_before hi1 _⟩

end pre

theorem PreHyp.a_notW {C Y T W : Finset V} {p : List V} {w a : V}
    (H : PreHyp G C Y T W p w a) : a ∉ W := by
  intro haW
  have := H.uniq a (pre_sub H.a_mem) haW
  subst this
  exact H.yC _ H.aY H.wC

/-! ### Attaching the prefixes to the model -/

def qual (W C A : Finset V) (p : List V) : Prop :=
  (∃ a ∈ A, p.head? = some a) ∧ ∃ w ∈ p, w ∈ W ∧ w ∈ C

noncomputable def extA (W C : Finset V) (L : List (List V)) (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter (fun u => ∃ p ∈ L, qual W C A p ∧ u ∈ pre W p)

theorem mem_extA {W C A : Finset V} {L : List (List V)} {u : V} :
    u ∈ extA W C L A ↔ u ∈ A ∨ ∃ p ∈ L, qual W C A p ∧ u ∈ pre W p := by
  unfold extA; simp

theorem sub_extA {W C A : Finset V} {L : List (List V)} : A ⊆ extA W C L A :=
  fun _ hu => mem_extA.2 (Or.inl hu)

section attach
variable {K : ℕ} {β : Finset V → Finset V} {h : ℕ}

theorem attach (hβ : Haven G K β) {C : Finset V} {R : List (Finset V)} (hg : Good G β h C R)
    {Y T W : Finset V} {L : List (List V)} {x0 : V}
    (hY : Y ⊆ nbhd G C) (hT : T ⊆ nbhd G C) (hWU : W ⊆ C ∪ nbhd G C)
    (hWY : W.card < Y.card) (hx0W : x0 ∈ W) (hx0C : x0 ∈ C)
    (hL : IsLinkage G C Y T L) (hcov : ∀ u ∈ W, ∃ p ∈ L, u ∈ p)
    (huniq : ∀ p ∈ L, ∀ u ∈ p, u ∈ W → ∀ u' ∈ p, u' ∈ W → u = u')
    (hK : (nbhd G C ∪ W).card < K)
    (hYC : ∀ y ∈ Y, y ∉ W → y ∉ nbhd G (β (nbhd G C ∪ W))) :
    ∃ R', Good G β h (β (nbhd G C ∪ W)) R' ∧ (β (nbhd G C ∪ W)).card < C.card := by
  have hXK : (nbhd G C).card < K :=
    lt_of_le_of_lt (Finset.card_le_card Finset.subset_union_left) hK
  have hfix : β (nbhd G C) = C := hg.fix
  have hC'C : β (nbhd G C ∪ W) ⊆ C := by
    have := hv_mono hβ (Finset.subset_union_left (s₂ := W)) hK; rwa [hfix] at this
  have hCconn : ConnectedSet G C := by have := hv_conn hβ hXK; rwa [hfix] at this
  have hXC : ∀ x ∈ nbhd G C, x ∉ C := fun x hx => (mem_nbhd.1 hx).1
  have hx0C' : x0 ∉ β (nbhd G C ∪ W) := fun hc =>
    hv_avoid hβ hK hc (Finset.mem_union_right _ hx0W)
  have hN' : nbhd G (β (nbhd G C ∪ W)) ⊆ nbhd G C ∪ W := hv_nbhd_sub hβ hK
  obtain ⟨y0, hy0, -⟩ := nbhd_ne_of_ssubset hCconn hC'C (hv_conn hβ hK).1 hx0C hx0C'
  have hpre : ∀ p ∈ L, ∀ w ∈ p, w ∈ W → w ∈ C → ∀ a, p.head? = some a →
      PreHyp G C Y T W p w a := fun p hp w hw hwW hwC a ha =>
    ⟨hL.1 p hp, fun y hy => hXC y (hY hy), fun t ht => hXC t (hT ht), hw, hwW, hwC,
      fun u hu huW => huniq p hp u hu huW w hw hwW, ha⟩
  have hext : ∀ {A u}, u ∈ extA W C L A → u ∈ A ∨
      ∃ p ∈ L, ∃ a ∈ A, ∃ w, PreHyp G C Y T W p w a ∧ u ∈ pre W p := by
    intro A u hu
    rcases mem_extA.1 hu with h | ⟨p, hp, ⟨⟨a, haA, ha⟩, w, hw, hwW, hwC⟩, hup⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, a, haA, w, hpre p hp w hw hwW hwC a ha, hup⟩
  -- prefixes avoid the new flap
  have hkey : ∀ {p w a}, PreHyp G C Y T W p w a → ∀ u ∈ pre W p, u ∉ β (nbhd G C ∪ W) := by
    intro p w a H u hu huC'
    by_cases huw : u = w
    · subst huw; exact hv_avoid hβ hK huC' (Finset.mem_union_right _ H.wW)
    · obtain ⟨q, hq⟩ := H.walk_avoid hu huw
      have haX : a ∈ nbhd G C := hY H.aY
      rcases reach_nbhd (hv_closed hβ hK) q huC' (fun z hz hza => by
          rcases hq z hz with h1 | ⟨hzC, hzW⟩
          · exact absurd h1 hza
          · intro hzU
            rcases Finset.mem_union.1 hzU with h2 | h2
            · exact hXC z h2 hzC
            · exact hzW h2) with h | h
      · exact hv_avoid hβ hK h (Finset.mem_union_left _ haX)
      · exact hYC a H.aY H.a_notW h
  -- model sets meet the new neighbourhood only in X
  have hAX : ∀ A ∈ R, ∀ u ∈ A, u ∈ nbhd G (β (nbhd G C ∪ W)) → u ∈ nbhd G C := by
    intro A hA u huA huN
    rcases Finset.mem_union.1 (hN' huN) with h1 | h1
    · exact h1
    · rcases Finset.mem_union.1 (hWU h1) with h2 | h2
      · exact absurd h2 (Finset.disjoint_left.1 (hg.model.avoidC A hA) huA)
      · exact h2
  -- a model set containing the head of a qualifying path meets N' nowhere
  have hAhead : ∀ A ∈ R, ∀ {p w a}, PreHyp G C Y T W p w a → a ∈ A →
      ∀ u ∈ A, u ∉ nbhd G (β (nbhd G C ∪ W)) := by
    intro A hA p w a H haA u huA huN
    have huX := hAX A hA u huA huN
    have := Finset.card_le_one.1 (hg.model.one A hA) u (Finset.mem_inter.2 ⟨huA, huX⟩) a
      (Finset.mem_inter.2 ⟨haA, hY H.aY⟩)
    subst this
    exact hYC u H.aY H.a_notW huN
  refine ⟨R.map (extA W C L), ⟨?_, ⟨y0, hy0⟩, hv_normalize hβ hK, ?_⟩,
    Finset.card_lt_card ⟨hC'C, fun hc => hx0C' (hc hx0C)⟩⟩
  · -- card bound
    have hsub : nbhd G (β (nbhd G C ∪ W)) ⊆ (nbhd G C \ Y) ∪ W := by
      intro u hu
      rcases Finset.mem_union.1 (hN' hu) with h1 | h1
      · by_cases huW : u ∈ W
        · exact Finset.mem_union_right _ huW
        · by_cases huY : u ∈ Y
          · exact absurd hu (hYC u huY huW)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, huY⟩)
      · exact Finset.mem_union_right _ h1
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (nbhd G C \ Y) W
    have h3 := Finset.card_sdiff_of_subset hY
    have h4 := Finset.card_le_card hY
    have h5 := hg.card_le
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- connected
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
      refine conn_hub sub_extA (hg.model.conn A hA) (fun x hx => ?_)
      rcases hext hx with h1 | ⟨p, hp, a, haA, w, H, hxp⟩
      · exact ⟨x, h1, .nil, fun z hz => by simp at hz; subst hz; exact sub_extA h1⟩
      · obtain ⟨q, hq⟩ := H.walk hxp
        exact ⟨a, haA, q, fun z hz => mem_extA.2 (Or.inr ⟨p, hp,
          ⟨⟨a, haA, H.ha⟩, w, H.hw, H.wW, H.wC⟩, hq z hz⟩)⟩
    · -- disjoint
      rw [List.pairwise_map]
      refine hg.model.disj.imp_of_mem (fun {A B} hA hB hAB => ?_)
      rw [Finset.disjoint_left]
      intro u huA huB
      rcases hext huA with h1 | ⟨p, hp, a, haA, w, H, hup⟩ <;>
        rcases hext huB with h2 | ⟨q, hq, b, hbB, w', H', huq⟩
      · exact Finset.disjoint_left.1 hAB h1 h2
      · rcases H'.cases huq with rfl | h3
        · exact Finset.disjoint_left.1 hAB h1 hbB
        · exact Finset.disjoint_left.1 (hg.model.avoidC A hA) h1 h3
      · rcases H.cases hup with rfl | h3
        · exact Finset.disjoint_left.1 hAB haA h2
        · exact Finset.disjoint_left.1 (hg.model.avoidC B hB) h2 h3
      · have hpq := lsame hL.2 p hp q hq u (pre_sub hup) (pre_sub huq)
        subst hpq
        have hab : a = b := by
          have := H.ha; rw [H'.ha] at this; exact (Option.some.inj this).symm
        subst hab
        exact Finset.disjoint_left.1 hAB haA hbB
    · -- avoid the new flap
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
      rw [Finset.disjoint_left]
      intro u hu huC'
      rcases hext hu with h1 | ⟨p, hp, a, haA, w, H, hup⟩
      · exact Finset.disjoint_left.1 (hg.model.avoidC A hA) h1 (hC'C huC')
      · exact hkey H u hup huC'
    · -- chain
      rw [List.isChain_map]
      exact hg.model.chain.imp (fun A B ⟨x, hx, y, hy, hxy⟩ =>
        ⟨x, sub_extA hx, y, sub_extA hy, hxy⟩)
    · -- at most one neighbourhood vertex
      intro A' hA'
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
      by_cases hq : ∃ p ∈ L, qual W C A p
      · obtain ⟨p, hp, ⟨a, haA, ha⟩, w, hw, hwW, hwC⟩ := hq
        have H := hpre p hp w hw hwW hwC a ha
        have hsub : extA W C L A ∩ nbhd G (β (nbhd G C ∪ W)) ⊆ {w} := by
          intro u hu
          obtain ⟨huA, huN⟩ := Finset.mem_inter.1 hu
          rw [Finset.mem_singleton]
          rcases hext huA with h1 | ⟨q, hq, b, hbB, w', H', huq⟩
          · exact absurd huN (hAhead A hA H haA u h1)
          · rcases H'.cases huq with h2 | h2
            · subst h2; exact absurd huN (hAhead A hA H' hbB u hbB)
            · have huW : u ∈ W := by
                rcases Finset.mem_union.1 (hN' huN) with h3 | h3
                · exact absurd h2 (hXC u h3)
                · exact h3
              have hab : a = b := Finset.card_le_one.1 (hg.model.one A hA) a
                (Finset.mem_inter.2 ⟨haA, hY H.aY⟩) b (Finset.mem_inter.2 ⟨hbB, hY H'.aY⟩)
              subst hab
              have hpq : p = q := lsame hL.2 p hp q hq a (pre_sub H.a_mem) (pre_sub H'.a_mem)
              subst hpq
              exact H.uniq u (pre_sub huq) huW
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : extA W C L A ∩ nbhd G (β (nbhd G C ∪ W)) ⊆ A ∩ nbhd G C := by
          intro u hu
          obtain ⟨huA, huN⟩ := Finset.mem_inter.1 hu
          rcases hext huA with h1 | ⟨p, hp, a, haA, w, H, _⟩
          · exact Finset.mem_inter.2 ⟨h1, hAX A hA u h1 huN⟩
          · exact absurd ⟨p, hp, ⟨a, haA, H.ha⟩, w, H.hw, H.wW, H.wC⟩ hq
        exact (Finset.card_le_card hsub).trans (hg.model.one A hA)
    · -- cover
      intro x hx
      by_cases hxX : x ∈ nbhd G C
      · obtain ⟨A, hA, hxA⟩ := hg.model.cover x hxX
        exact ⟨extA W C L A, List.mem_map_of_mem hA, sub_extA hxA⟩
      · have hxW : x ∈ W := by
          rcases Finset.mem_union.1 (hN' hx) with h1 | h1
          · exact absurd h1 hxX
          · exact h1
        have hxC : x ∈ C := by
          rcases Finset.mem_union.1 (hWU hxW) with h2 | h2
          · exact h2
          · exact absurd h2 hxX
        obtain ⟨p, hp, hxp⟩ := hcov x hxW
        obtain ⟨a, ha, haY⟩ := (hL.1 p hp).2.1
        obtain ⟨A, hA, haA⟩ := hg.model.cover a (hY haY)
        have H := hpre p hp x hxp hxW hxC a ha
        exact ⟨extA W C L A, List.mem_map_of_mem hA,
          mem_extA.2 (Or.inr ⟨p, hp, ⟨⟨a, haA, ha⟩, x, hxp, hxW, hxC⟩, H.w_mem⟩)⟩

end attach

/-! ### The Menger step -/

theorem mem_of_head {p : List V} {a : V} (ha : p.head? = some a) : a ∈ p :=
  List.mem_of_mem_head? ha

theorem sep_through {U S T W D : Finset V} (hW : Menger.IsABSep G U S T W)
    (hD : ConnectedSet G D) (hDU : D ⊆ U) {y z c c' : V} (hy : y ∈ S) (hz : z ∈ T)
    (hyU : y ∈ U) (hzU : z ∈ U) (hyc : G.Adj y c) (hzc : G.Adj z c') (hc : c ∈ D)
    (hc' : c' ∈ D) (hyW : y ∉ W) (hzW : z ∉ W) : ∃ w ∈ W, w ∈ D := by
  obtain ⟨q, hq⟩ := hD.2 c hc c' hc'
  let r : G.Walk y z := .cons hyc (q.append (.cons hzc.symm .nil))
  have hr : ∀ v ∈ r.support, v = y ∨ v ∈ q.support ∨ v = z := by
    intro v hv
    simp only [r, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hv
    tauto
  obtain ⟨w, hwW, hw⟩ := walk_meets_sep hW r hy hz (fun v hv => by
    rcases hr v hv with rfl | h1 | rfl
    · exact hyU
    · exact hDU (hq v h1)
    · exact hzU)
  rcases hr w hw with rfl | h1 | rfl
  · exact absurd hwW hyW
  · exact ⟨w, hwW, hq w h1⟩
  · exact absurd hwW hzW

section mstep
variable {K : ℕ} {β : Finset V → Finset V} {h k : ℕ}

theorem menger_step (hβ : Haven G K β) (hhk : h + k ≤ K) (hk : 1 ≤ k) {C : Finset V} {R : List (Finset V)}
    (hg : Good G β h C R) (hnot : ¬ XLinked G C (nbhd G C) k) :
    ∃ C' R', Good G β h C' R' ∧ C'.card < C.card := by
  unfold XLinked at hnot
  push Not at hnot
  obtain ⟨Y, Z, hY, hZ, hYZ, hYk, hno⟩ := hnot
  have hXC : ∀ x ∈ nbhd G C, x ∉ C := fun x hx => (mem_nbhd.1 hx).1
  have hXK : (nbhd G C).card < K := by have := hg.card_le; omega
  have hfix : β (nbhd G C) = C := hg.fix
  have hCconn : ConnectedSet G C := by have := hv_conn hβ hXK; rwa [hfix] at this
  have hYU : Y ⊆ C ∪ Y ∪ Z := fun y hy => by simp [hy]
  have hZU : Z ⊆ C ∪ Y ∪ Z := fun y hy => by simp [hy]
  have hex : ∃ m, ∃ W ⊆ C ∪ Y ∪ Z, Menger.IsABSep G (C ∪ Y ∪ Z) Y Z W ∧ W.card = m := by
    refine ⟨(C ∪ Y ∪ Z).card, C ∪ Y ∪ Z, subset_refl _, fun p hp => ?_, rfl⟩
    obtain ⟨a, ha, haY⟩ := hp.2.2.2.2.1
    exact ⟨a, hYU haY, mem_of_head ha⟩
  obtain ⟨W, hWU, hWsep, hWcard⟩ := Nat.find_spec hex
  have hmin : ∀ X ⊆ C ∪ Y ∪ Z, Menger.IsABSep G (C ∪ Y ∪ Z) Y Z X → Nat.find hex ≤ X.card :=
    fun X hX hs => Nat.find_min' hex ⟨X, hX, hs, rfl⟩
  obtain ⟨L, hLlen, hL⟩ := trim_linkage G C Y Z _
    (Menger.menger_set G (C ∪ Y ∪ Z) Y Z hYU hZU _ hmin)
  have hWY : W.card < Y.card := by
    by_contra hc
    push Not at hc
    apply hno (L.take Y.card) (by simp; omega)
    exact ⟨fun p hp => hL.1 p (List.mem_of_mem_take hp), hL.2.sublist (List.take_sublist _ _)⟩
  have hmeet : ∀ p ∈ L, ∃ w ∈ W, w ∈ p := fun p hp => hWsep p (cpath_abpath (hL.1 p hp))
  let s : ∀ p ∈ L.toFinset, V := fun p hp => Classical.choose (hmeet p (List.mem_toFinset.1 hp))
  have hs : ∀ p hp, s p hp ∈ W ∧ s p hp ∈ p := fun p hp =>
    Classical.choose_spec (hmeet p (List.mem_toFinset.1 hp))
  have hsurj := Finset.surj_on_of_inj_on_of_card_le s (fun p hp => (hs p hp).1)
    (fun p q hp hq hpq => lsame hL.2 p (List.mem_toFinset.1 hp) q (List.mem_toFinset.1 hq) _
      (hs p hp).2 (hpq ▸ (hs q hq).2))
    (by rw [List.toFinset_card_of_nodup (linkage_nodup hL), hLlen, hWcard])
  have hcov : ∀ u ∈ W, ∃ p ∈ L, u ∈ p := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := hsurj u hu
    exact ⟨p, List.mem_toFinset.1 hp, (hs p hp).2⟩
  have huniq : ∀ p ∈ L, ∀ u ∈ p, u ∈ W → ∀ u' ∈ p, u' ∈ W → u = u' := by
    intro p hp u hu huW u' hu' hu'W
    obtain ⟨q, hq, rfl⟩ := hsurj u huW
    obtain ⟨q', hq', rfl⟩ := hsurj u' hu'W
    have h1 := lsame hL.2 p hp q (List.mem_toFinset.1 hq) _ hu (hs q hq).2
    have h2 := lsame hL.2 p hp q' (List.mem_toFinset.1 hq') _ hu' (hs q' hq').2
    subst h1; subst h2; rfl
  -- vertices of Y and Z outside W
  have hYW : ∃ y ∈ Y, y ∉ W := by
    by_contra hc; push Not at hc
    exact absurd (Finset.card_le_card hc) (by omega)
  have hZW : ∃ z ∈ Z, z ∉ W := by
    by_contra hc; push Not at hc
    exact absurd (Finset.card_le_card hc) (by omega)
  obtain ⟨y1, hy1, hy1W⟩ := hYW
  obtain ⟨z1, hz1, hz1W⟩ := hZW
  obtain ⟨-, c1, hc1, hyc1⟩ := mem_nbhd.1 (hY hy1)
  obtain ⟨-, c2, hc2, hzc2⟩ := mem_nbhd.1 (hZ hz1)
  obtain ⟨x0, hx0W, hx0C⟩ := sep_through hWsep hCconn (fun x hx => by simp [hx]) hy1 hz1
    (hYU hy1) (hZU hz1) hyc1 hzc2 hc1 hc2 hy1W hz1W
  have hWU' : W ⊆ C ∪ nbhd G C := by
    intro w hw
    have := hWU hw
    simp only [Finset.mem_union] at this ⊢
    rcases this with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (hY h1)
    · exact Or.inr (hZ h1)
  have hK : (nbhd G C ∪ W).card < K := by
    have := Finset.card_union_le (nbhd G C) W
    have := hg.card_le
    omega
  have hC'C : β (nbhd G C ∪ W) ⊆ C := by
    have := hv_mono hβ (Finset.subset_union_left (s₂ := W)) hK; rwa [hfix] at this
  -- one side is clean
  by_cases hside : ∀ y ∈ Y, y ∉ W → y ∉ nbhd G (β (nbhd G C ∪ W))
  · obtain ⟨R', hR'⟩ := attach hβ hg hY hZ hWU' hWY hx0W hx0C hL hcov huniq hK hside
    exact ⟨_, R', hR'⟩
  · have hside' : ∀ z ∈ Z, z ∉ W → z ∉ nbhd G (β (nbhd G C ∪ W)) := by
      intro z hz hzW hzN
      apply hside
      intro y hy hyW hyN
      obtain ⟨-, c, hc, hyc⟩ := mem_nbhd.1 hyN
      obtain ⟨-, c', hc', hzc⟩ := mem_nbhd.1 hzN
      obtain ⟨w, hwW, hwC'⟩ := sep_through hWsep (hv_conn hβ hK)
        (fun x hx => by simp [hC'C hx]) hy hz (hYU hy) (hZU hz) hyc hzc hc hc' hyW hzW
      exact hv_avoid hβ hK hwC' (Finset.mem_union_right _ hwW)
    obtain ⟨R', hR'⟩ := attach hβ hg hZ hY hWU' (by omega) hx0W hx0C (linkage_reverse hL)
      (fun u hu => by
        obtain ⟨p, hp, hup⟩ := hcov u hu
        exact ⟨p.reverse, List.mem_map_of_mem hp, List.mem_reverse.2 hup⟩)
      (fun p' hp' u hu huW u' hu' hu'W => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
        exact huniq p hp u (List.mem_reverse.1 hu) huW u' (List.mem_reverse.1 hu') hu'W)
      hK hside'
    exact ⟨_, R', hR'⟩

/-! ### Descent -/

theorem descent (hβ : Haven G K β) (hhk : h + k ≤ K) (hk : 1 ≤ k) : ∀ n, ∀ C R, C.card = n →
    Good G β h C R → ∃ C R, Good G β h C R ∧ (nbhd G C).card = h ∧ XLinked G C (nbhd G C) k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C R hn hg
    by_cases hlt : (nbhd G C).card < h
    · obtain ⟨C', R', hg', hlt'⟩ := growth hβ (by omega) hg hlt
      exact ih _ (hn ▸ hlt') C' R' rfl hg'
    · have heq : (nbhd G C).card = h := le_antisymm hg.card_le (by omega)
      by_cases hx : XLinked G C (nbhd G C) k
      · exact ⟨C, R, hg, heq, hx⟩
      · obtain ⟨C', R', hg', hlt'⟩ := menger_step hβ hhk hk hg hx
        exact ih _ (hn ▸ hlt') C' R' rfl hg'

end mstep

end ExGrid_mesh_aux

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (K : ℕ)
    (β : Finset V → Finset V) (hβ : StableMSR.Recovery.Havens.Haven G K β) (h k : ℕ)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hK : h + k ≤ K) :
    ∃ (C : Finset V) (t : ℕ) (M : Fin t → Finset V),
      (nbhd G C).card = h ∧ XLinked G C (nbhd G C) k ∧
      (∀ i, (G.induce (M i : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i, Disjoint (M i) C) ∧
      (∀ i j : Fin t, i.val + 1 = j.val → ∃ x ∈ M i, ∃ y ∈ M j, G.Adj x y) ∧
      (∀ i, (M i ∩ nbhd G C).card ≤ 1) ∧
      nbhd G C ⊆ Finset.univ.biUnion M := by
  obtain ⟨C0, R0, hg0⟩ := ExGrid_mesh_aux.base hβ (by omega) hh
  obtain ⟨C, R, hg, hcard, hlink⟩ := ExGrid_mesh_aux.descent hβ hK hk _ C0 R0 rfl hg0
  have hm := hg.model
  refine ⟨C, R.length, fun i => R[i], hcard, hlink, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ExGrid_mesh_aux.conn_induce (hm.conn _ (List.getElem_mem _))
  · intro i j hij
    have hp := List.pairwise_iff_getElem.1 hm.disj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
    · exact hp i j i.2 j.2 h1
    · exact (hp j i j.2 i.2 h1).symm
  · intro i
    exact hm.avoidC _ (List.getElem_mem _)
  · intro i j hij
    obtain ⟨j, hj⟩ := j
    simp only at hij
    subst hij
    exact List.isChain_iff_getElem.1 hm.chain i hj
  · intro i
    exact hm.one _ (List.getElem_mem _)
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := hm.cover x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hA
    exact Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_univ _, hxA⟩
