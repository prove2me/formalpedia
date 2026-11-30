-- Prove2me | solution 1 for SPGT.S10.hyperprism_end
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:18.40014+00:00
-- url     : https://prove2.me/submissions/0c538e78-6d96-45d7-9f88-4443d159bbe9

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Theorems.hex_06.hex_18.Thm_SPGT_Tools_lemma_2_6
import Theorems.hex_1a.hex_fb.Thm_SPGT_Tools_lemma_2_7_1
import Theorems.hex_9a.hex_d5.Thm_SPGT_Tools_lemma_4_5
import Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity
set_option autoImplicit false
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace S10E
variable {V : Type*}
section comp
variable {G : SimpleGraph V}
theorem reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section conn
variable {G : SimpleGraph V}
theorem rset_eq {X : Set V} {x y : V} (hy : y ∈ RSet G X x) : RSet G X y = RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  ext z; constructor
  · rintro ⟨_, hz, hr'⟩; exact ⟨hx, hz, hr.trans hr'⟩
  · rintro ⟨_, hz, hr'⟩; exact ⟨hyX, hz, hr.symm.trans hr'⟩
theorem rset_adj {X : Set V} {x y z : V} (hy : y ∈ RSet G X x) (hz : z ∈ X) (h : G.Adj y z) :
    z ∈ RSet G X x := by
  obtain ⟨hx, hyX, hr⟩ := hy
  exact ⟨hx, hz, hr.trans (reach_of_adj hyX hz h)⟩
theorem conn_hub {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ x ∈ X, ∃ T ⊆ X, x ∈ T ∧ z ∈ T ∧ IsConnectedSet G T) : IsConnectedSet G X := by
  have key : ∀ x (hx : x ∈ X), (G.induce X).Reachable ⟨z, hz⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨T, hTX, hxT, hzT, hT⟩ := h x hx
    exact reach_mono hTX hzT hxT (hT z hzT x hxT)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
theorem conn_union {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T) {x : V}
    (hxS : x ∈ S) (hxT : x ∈ T) : IsConnectedSet G (S ∪ T) := by
  apply conn_hub (z := x) (Or.inl hxS)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨S, Set.subset_union_left, hy, hxS, hS⟩
  · exact ⟨T, Set.subset_union_right, hy, hxT, hT⟩
theorem conn_insert {Y : Set V} (hY : IsConnectedSet G Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : G.Adj v y0) : IsConnectedSet G (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : G.induce Y →g G.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (G.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (G.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
theorem conn_union_adj {S T : Set V} (hS : IsConnectedSet G S) (hT : IsConnectedSet G T)
    {x y : V} (hx : x ∈ S) (hy : y ∈ T) (hxy : G.Adj x y) : IsConnectedSet G (S ∪ T) := by
  have h1 : IsConnectedSet G (insert y S) := conn_insert hS hx hxy.symm
  have he : S ∪ T = insert y S ∪ T := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inr hy
      · exact Or.inl h
      · exact Or.inr h
  rw [he]; exact conn_union h1 hT (Set.mem_insert _ _) hy
theorem conn_single (x : V) : IsConnectedSet G {x} := by
  intro u hu v hv
  simp only [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv; rfl
theorem conn_of_chain : ∀ (l : List V),
    (∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h)) →
    IsConnectedSet G {v | v ∈ l}
  | [], _ => by intro u hu; simp at hu
  | [x], _ => by
    intro u hu v hv
    simp only [List.mem_singleton, Set.mem_ofPred_eq] at hu hv
    subst hu; subst hv; rfl
  | x :: y :: l, h => by
    have ih := conn_of_chain (y :: l) (fun i hi => by
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this)
    have hxy : G.Adj x y := by simpa using h 0 (by simp)
    have := conn_insert ih (y0 := y) (by simp) hxy
    convert this using 1
    ext v; simp
theorem chain_of_ip {l : List V} (hl : IsInducedPath G l) :
    ∀ i (h : i + 1 < l.length), G.Adj (l[i]'(by omega)) (l[i + 1]'h) := by
  intro i h
  have := (hl.2.2 ⟨i, by omega⟩ ⟨i + 1, h⟩).2 (Or.inl rfl)
  simpa using this
theorem comp_eq_of_conn {X C : Set V} (hX : IsConnectedSet G X) (hC : IsComponentOf G X C) :
    C = X :=
  Set.Subset.antisymm hC.2.1 (hC.2.2.2 X hC.2.1 le_rfl hX)
theorem comp_meets {X P Q : Set V}
    (h : ∀ c ∈ X, ∃ T ⊆ X, c ∈ T ∧ IsConnectedSet G T ∧ (T ∩ P).Nonempty ∧ (T ∩ Q).Nonempty)
    (C : Set V) (hC : IsComponentOf G X C) : (C ∩ P).Nonempty ∧ (C ∩ Q).Nonempty := by
  obtain ⟨c, hc⟩ := hC.1
  obtain ⟨T, hTX, hcT, hT, ⟨p, hpT, hp⟩, ⟨q, hqT, hq⟩⟩ := h c (hC.2.1 hc)
  have hu : IsConnectedSet G (C ∪ T) := conn_union hC.2.2.1 hT hc hcT
  have hsub := hC.2.2.2 (C ∪ T) Set.subset_union_left (Set.union_subset hC.2.1 hTX) hu
  exact ⟨⟨p, hsub (Or.inr hpT), hp⟩, ⟨q, hsub (Or.inr hqT), hq⟩⟩
end conn
section lists
theorem isInducedPath_reverse (G : SimpleGraph V) (P : List V) :
    IsInducedPath G P → IsInducedPath G P.reverse := by
  intro ⟨hne, hnd, hadj⟩
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem mem_trich {l : List V} {v : V} (hv : v ∈ l) :
    l.head? = some v ∨ l.getLast? = some v ∨ v ∈ l.tail.dropLast := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  rcases List.mem_cons.mp hv with rfl | hv'
  · left; simp
  · right
    have hne : t ≠ [] := List.ne_nil_of_mem hv'
    rw [← List.dropLast_append_getLast hne] at hv'
    rcases List.mem_append.mp hv' with h | h
    · right; simpa using h
    · left
      simp only [List.mem_singleton] at h
      rw [h, List.getLast?_cons, List.getLast?_eq_some_getLast hne]
      simp
theorem mem_tail_dropLast_reverse {l : List V} {v : V} :
    v ∈ l.reverse.tail.dropLast ↔ v ∈ l.tail.dropLast := by
  rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, List.tail_dropLast]
end lists
section rung
variable {G : SimpleGraph V} {A' C' B' : Set V}
theorem rung_mem {r : List V} (h : IsRung G A' C' B' r) {v : V} (hv : v ∈ r) :
    v ∈ A' ∨ v ∈ C' ∨ v ∈ B' := by
  obtain ⟨_, ⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, hint⟩ := h
  rcases mem_trich hv with h | h | h
  · rw [hx] at h; cases h; exact Or.inl hxA
  · rw [hy] at h; cases h; exact Or.inr (Or.inr hyB)
  · exact Or.inr (Or.inl (hint v h))
theorem rung_len (hAB : Disjoint A' B') {r : List V} (h : IsRung G A' C' B' r) : 2 ≤ r.length := by
  obtain ⟨_, ⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, _⟩ := h
  rcases r with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hx
  · simp at hx hy; subst hx; subst hy; exact absurd hyB (Set.disjoint_left.1 hAB hxA)
  · simp
theorem rung_cons {r : List V} (hAB : Disjoint A' B') (h : IsRung G A' C' B' r) :
    ∃ x w t, r = x :: w :: t := by
  have := rung_len hAB h
  rcases r with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at this
  · simp at this
  · exact ⟨a, b, t, rfl⟩
theorem rung_headA (hAC : Disjoint A' C') (hAB : Disjoint A' B') {r : List V}
    (h : IsRung G A' C' B' r) {v : V} (hv : v ∈ r) (hvA : v ∈ A') : r.head? = some v := by
  obtain ⟨_, ⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, hint⟩ := h
  rcases mem_trich hv with h | h | h
  · exact h
  · rw [hy] at h; cases h; exact absurd hyB (Set.disjoint_left.1 hAB hvA)
  · exact absurd (hint v h) (Set.disjoint_left.1 hAC hvA)
theorem rung_tail (hAC : Disjoint A' C') (hAB : Disjoint A' B') {r : List V}
    (h : IsRung G A' C' B' r) :
    IsConnectedSet G {v | v ∈ r.tail} ∧ (∀ v ∈ r.tail, v ∈ C' ∨ v ∈ B') ∧
      (∃ y ∈ r.tail, y ∈ B') ∧ (∀ v ∈ r, v ∉ A' → v ∈ r.tail) ∧
      (∃ x ∈ A', ∃ w ∈ r.tail, r.head? = some x ∧ G.Adj x w) := by
  obtain ⟨x, w, t, rfl⟩ := rung_cons hAB h
  have h' := h
  obtain ⟨hp, ⟨x', hx, hxA⟩, ⟨y, hy, hyB⟩, hint⟩ := h
  simp only [List.head?_cons, Option.some.injEq] at hx
  subst hx
  have hnd := hp.2.1
  have hxn : x ∉ w :: t := (List.nodup_cons.mp hnd).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply conn_of_chain
    intro i hi
    have := chain_of_ip hp (i + 1) (by simp at hi ⊢; omega)
    simpa using this
  · intro v hv
    rcases rung_mem h' (List.mem_cons_of_mem _ hv) with h1 | h1 | h1
    · exfalso
      have := rung_headA hAC hAB h' (List.mem_cons_of_mem _ hv) h1
      simp at this; subst this; exact hxn hv
    · exact Or.inl h1
    · exact Or.inr h1
  · refine ⟨y, ?_, hyB⟩
    rw [List.getLast?_cons_cons] at hy
    exact List.mem_of_getLast? hy
  · intro v hv hvA
    rcases List.mem_cons.mp hv with rfl | h1
    · exact absurd hxA hvA
    · exact h1
  · refine ⟨x, hxA, w, List.mem_cons_self, rfl, ?_⟩
    have := chain_of_ip hp 0 (by simp)
    simpa using this
theorem rung_rev {r : List V} (h : IsRung G A' C' B' r) : IsRung G B' C' A' r.reverse := by
  obtain ⟨hp, ⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, hint⟩ := h
  refine ⟨isInducedPath_reverse G r hp, ⟨y, by rw [List.head?_reverse]; exact hy, hyB⟩,
    ⟨x, by rw [List.getLast?_reverse]; exact hx, hxA⟩,
    fun v hv => hint v (mem_tail_dropLast_reverse.1 hv)⟩
end rung
section hp
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
theorem hpS_A {i : Fin 3} {x : V} (h : x ∈ A i) : x ∈ hpS A C B i := Or.inl (Or.inl h)
theorem hpS_C {i : Fin 3} {x : V} (h : x ∈ C i) : x ∈ hpS A C B i := Or.inl (Or.inr h)
theorem hpS_B {i : Fin 3} {x : V} (h : x ∈ B i) : x ∈ hpS A C B i := Or.inr h
theorem hpV_of {i : Fin 3} {x : V} (h : x ∈ hpS A C B i) : x ∈ hpV A C B := ⟨i, h⟩
theorem side_eq (hH : IsHyperprism G A C B) {i j : Fin 3} {x : V} (hi : x ∈ hpS A C B i)
    (hj : x ∈ hpS A C B j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.1 (hH.2.2.1 i j hne) hi hj
theorem A_not_B (hH : IsHyperprism G A C B) {i j : Fin 3} {x : V} (hA : x ∈ A i)
    (hB : x ∈ B j) : False := by
  have := side_eq hH (hpS_A hA) (hpS_B (C := C) hB); subst this
  exact Set.disjoint_left.1 (hH.2.1 i).2.1 hA hB
theorem A_not_C (hH : IsHyperprism G A C B) {i j : Fin 3} {x : V} (hA : x ∈ A i)
    (hC : x ∈ C j) : False := by
  have := side_eq hH (hpS_A hA) (hpS_C (B := B) hC); subst this
  exact Set.disjoint_left.1 (hH.2.1 i).1 hA hC
theorem C_not_B (hH : IsHyperprism G A C B) {i j : Fin 3} {x : V} (hC : x ∈ C i)
    (hB : x ∈ B j) : False := by
  have := side_eq hH (hpS_C hC) (hpS_B (A := A) hB); subst this
  exact Set.disjoint_left.1 (hH.2.1 i).2.2 hC hB
theorem cross (hH : IsHyperprism G A C B) {i j : Fin 3} (hij : i ≠ j) {x y : V}
    (hx : x ∈ hpS A C B i) (hy : y ∈ hpS A C B j) :
    G.Adj x y ↔ (x ∈ A i ∧ y ∈ A j) ∨ (x ∈ B i ∧ y ∈ B j) :=
  hH.2.2.2.1 i j hij x hx y hy
theorem hpS_swap {i : Fin 3} : hpS B C A i = hpS A C B i := by
  ext x; simp only [hpS, Set.mem_union]; tauto
theorem hpV_swap : hpV B C A = hpV A C B := by
  ext x; simp only [hpV, Set.mem_setOf_eq, hpS_swap]
theorem hp_swap (hH : IsHyperprism G A C B) : IsHyperprism G B C A := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨r, hr, hre⟩⟩ := hH
  refine ⟨fun i => ⟨(h1 i).2.2, (h1 i).2.1, (h1 i).1⟩,
    fun i => ⟨(h2 i).2.2.symm, (h2 i).2.1.symm, (h2 i).1.symm⟩, ?_, ?_, ?_,
    ⟨r.reverse, rung_rev hr, by simpa using hre⟩⟩
  · intro i j hij
    rw [hpS_swap (A := A) (C := C) (B := B), hpS_swap (A := A) (C := C) (B := B)]
    exact h3 i j hij
  · intro i j hij x hx y hy
    rw [hpS_swap (A := A) (C := C) (B := B)] at hx hy
    rw [h4 i j hij x hx y hy]; tauto
  · intro i v hv
    rw [hpS_swap (A := A) (C := C) (B := B)] at hv
    obtain ⟨p, hp, hvp⟩ := h5 i v hv
    exact ⟨p.reverse, rung_rev hp, List.mem_reverse.2 hvp⟩
theorem rung_of (hH : IsHyperprism G A C B) {i : Fin 3} {v : V} (hv : v ∈ hpS A C B i) :
    ∃ p, IsRung G (A i) (C i) (B i) p ∧ v ∈ p := hH.2.2.2.2.1 i v hv
theorem rung_sub (hH : IsHyperprism G A C B) {i : Fin 3} {r : List V}
    (hr : IsRung G (A i) (C i) (B i) r) {v : V} (hv : v ∈ r) : v ∈ hpS A C B i := by
  rcases rung_mem hr hv with h | h | h
  · exact hpS_A h
  · exact hpS_C h
  · exact hpS_B h
end hp
theorem bsp_core [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (X Y L Q : Set V) (v r0 : V)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hLn : L.Nonempty)
    (hr0 : r0 ∉ X ∪ Y ∪ L)
    (hXY : Disjoint X Y) (hXL : Disjoint X L) (hYL : Disjoint Y L)
    (hQY : Disjoint Q Y) (hQL : Disjoint Q L)
    (hLN : ∀ l ∈ L, ∀ w, G.Adj l w → w ∈ X ∪ Y ∪ L)
    (hXYc : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (hvQ : v ∉ Q) (hvY : v ∉ Y) (hvc : ∀ y ∈ Y, G.Adj v y) (hva : ∀ q ∈ Q, ¬ G.Adj v q)
    (hQc : IsConnectedSet G Q) (hYQ : ∀ y ∈ Y, ∃ q ∈ Q, G.Adj y q)
    (hQLa : ∀ q ∈ Q, ∀ l ∈ L, ¬ G.Adj q l) : AdmitsBalancedSkewPartition G := by
  have hbal1 : IsBalanced G Q Y := SPGT.Tools.lemma_2_6 G hG Q Y hQY v hvQ hvY hvc hva
  have hbal2 : IsBalanced G L Y :=
    SPGT.Tools.lemma_2_7_1 G hG Q Y L hQY hQL hYL hbal1 hQc hYQ (fun a ha l hl => hQLa a ha l hl)
  refine SPGT.Tools.lemma_4_5 G hG X Y L (X ∪ Y ∪ L)ᶜ hXn hYn hLn ⟨r0, hr0⟩ ?_ hXY hXL ?_ hYL
    ?_ ?_ ?_ (fun x hx y hy => hXYc x hx y hy) (Or.inr (Or.inr hbal2))
  · ext w; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  · exact Set.disjoint_left.2 fun w hw hwR => hwR (Or.inl (Or.inl hw))
  · exact Set.disjoint_left.2 fun w hw hwR => hwR (Or.inl (Or.inr hw))
  · exact Set.disjoint_left.2 fun w hw hwR => hwR (Or.inr hw)
  · exact fun l hl r hr hadj => hr (hLN l hl r hadj)
theorem a_case [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Fin 3 → Set V} (hH : IsHyperprism G A C B) (F : Set V) (hFn : F.Nonempty)
    (hFO : ∀ v ∈ F, v ∉ hpV A C B)
    (hFN : ∀ f ∈ F, ∀ w, G.Adj f w → w ∈ F ∨ ∃ i, w ∈ A i) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨b, hb⟩ := (hH.1 1).2.2
  obtain ⟨v, hv⟩ := (hH.1 2).1
  obtain ⟨c, hc⟩ := (hH.1 0).2.1
  have hAC0 := (hH.2.1 0).1
  have hAB0 := (hH.2.1 0).2.1
  have hQs : ∀ q ∈ C 0 ∪ B 0 ∪ {b}, (q ∈ C 0 ∨ q ∈ B 0) ∨ q = b := by
    intro q hq
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr (Set.mem_singleton_iff.mp hq)
  have hQH : ∀ q ∈ C 0 ∪ B 0 ∪ {b}, q ∈ hpV A C B := by
    intro q hq
    rcases hQs q hq with (h | h) | rfl
    · exact hpV_of (hpS_C h)
    · exact hpV_of (hpS_B h)
    · exact hpV_of (hpS_B hb)
  have hQA : ∀ q ∈ C 0 ∪ B 0 ∪ {b}, ∀ i, q ∉ A i := by
    intro q hq i hqA
    rcases hQs q hq with (h | h) | rfl
    · exact A_not_C hH hqA h
    · exact A_not_B hH hqA h
    · exact A_not_B hH hqA hb
  apply bsp_core hG (A 1 ∪ A 2) (A 0) F (C 0 ∪ B 0 ∪ {b}) v c ⟨v, Or.inr hv⟩ (hH.1 0).1 hFn
  · intro h
    rcases h with (h | h) | h
    · rcases h with h | h <;> exact A_not_C hH h hc
    · exact A_not_C hH h hc
    · exact hFO c h (hpV_of (hpS_C hc))
  · refine Set.disjoint_left.2 fun x hx hx0 => ?_
    rcases hx with h | h
    · exact absurd (side_eq hH (hpS_A (C := C) (B := B) h) (hpS_A hx0)) (by decide)
    · exact absurd (side_eq hH (hpS_A (C := C) (B := B) h) (hpS_A hx0)) (by decide)
  · refine Set.disjoint_left.2 fun x hx hxF => ?_
    rcases hx with h | h
    · exact hFO x hxF (hpV_of (hpS_A h))
    · exact hFO x hxF (hpV_of (hpS_A h))
  · exact Set.disjoint_left.2 fun x hx hxF => hFO x hxF (hpV_of (hpS_A hx))
  · exact Set.disjoint_left.2 fun q hq hq0 => hQA q hq 0 hq0
  · exact Set.disjoint_left.2 fun q hq hqF => hFO q hqF (hQH q hq)
  · intro l hl w hw
    rcases hFN l hl w hw with h | ⟨i, h⟩
    · exact Or.inr h
    · fin_cases i
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
  · intro x hx y hy
    rcases hx with h | h
    · exact (cross hH (by decide) (hpS_A h) (hpS_A hy)).2 (Or.inl ⟨h, hy⟩)
    · exact (cross hH (by decide) (hpS_A h) (hpS_A hy)).2 (Or.inl ⟨h, hy⟩)
  · intro h; exact hQA v h 2 hv
  · intro h; exact absurd (side_eq hH (hpS_A (C := C) (B := B) h) (hpS_A hv)) (by decide)
  · intro y hy; exact (cross hH (by decide) (hpS_A hv) (hpS_A hy)).2 (Or.inl ⟨hv, hy⟩)
  · intro q hq hadj
    rcases hQs q hq with (h | h) | rfl
    · rcases (cross hH (by decide) (hpS_A hv) (hpS_C h)).1 hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact A_not_C hH h2 h
      · exact A_not_B hH hv h1
    · rcases (cross hH (by decide) (hpS_A hv) (hpS_B h)).1 hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact A_not_B hH h2 h
      · exact A_not_B hH hv h1
    · rcases (cross hH (by decide) (hpS_A hv) (hpS_B hb)).1 hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact A_not_B hH h2 hb
      · exact A_not_B hH hv h1
  · 
    apply conn_hub (z := b) (Or.inr rfl)
    intro x hx
    rcases hQs x hx with hx' | rfl
    · have hxS : x ∈ hpS A C B 0 := by
        rcases hx' with h | h
        · exact hpS_C h
        · exact hpS_B h
      obtain ⟨r, hr, hxr⟩ := rung_of hH hxS
      obtain ⟨hconn, hsub, ⟨y, hyt, hyB⟩, hnA, -⟩ := rung_tail hAC0 hAB0 hr
      have hyb : G.Adj y b := (cross hH (by decide) (hpS_B hyB) (hpS_B hb)).2 (Or.inr ⟨hyB, hb⟩)
      refine ⟨{w | w ∈ r.tail} ∪ {b}, ?_, Or.inl (hnA x hxr (hQA x hx 0)), Or.inr rfl,
        conn_union_adj hconn (conn_single b) hyt rfl hyb⟩
      rintro w (hw | hw)
      · rcases hsub w hw with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
      · exact Or.inr hw
    · exact ⟨{x}, fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hx, rfl, rfl,
        conn_single x⟩
  · intro y hy
    obtain ⟨r, hr, hyr⟩ := rung_of hH (hpS_A (C := C) (B := B) hy)
    have hhead := rung_headA hAC0 hAB0 hr hyr hy
    obtain ⟨-, hsub, -, -, ⟨x, -, w, hw, hx, hxw⟩⟩ := rung_tail hAC0 hAB0 hr
    rw [hhead] at hx; cases hx
    refine ⟨w, ?_, hxw⟩
    rcases hsub w hw with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · intro q hq l hl hadj
    rcases hFN l hl q hadj.symm with h | ⟨i, h⟩
    · exact hFO q h (hQH q hq)
    · exact hQA q hq i h
theorem b_case [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Fin 3 → Set V} (hH : IsHyperprism G A C B) (F : Set V) (hFn : F.Nonempty)
    (hFO : ∀ v ∈ F, v ∉ hpV A C B)
    (hFN : ∀ f ∈ F, ∀ w, G.Adj f w → w ∈ F ∨ ∃ i, w ∈ B i) :
    AdmitsBalancedSkewPartition G := by
  refine a_case hG (hp_swap hH) F hFn ?_ hFN
  rw [hpV_swap]; exact hFO
theorem fin_ne1 (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
theorem fin_ne2 (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
theorem fin_ne12 (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide
theorem fin_cases3 (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide
theorem rung_conn {G : SimpleGraph V} {A' C' B' : Set V} {r : List V}
    (hr : IsRung G A' C' B' r) : IsConnectedSet G {v | v ∈ r} :=
  conn_of_chain r (chain_of_ip hr.1)
def Xi (G : SimpleGraph V) (A C B : Fin 3 → Set V) (i : Fin 3) : Set V :=
  {v | v ∈ hpS A C B i ∨ (v ∉ hpV A C B ∧
    ∃ x ∈ hpS A C B i, x ∈ attach G (hpV A C B) (RSet G (hpV A C B)ᶜ v))}
def LocH (G : SimpleGraph V) (A C B : Fin 3 → Set V) : Prop :=
  ∀ v, v ∉ hpV A C B → ∃ i, attach G (hpV A C B) (RSet G (hpV A C B)ᶜ v) ⊆ hpS A C B i ∧
    (attach G (hpV A C B) (RSet G (hpV A C B)ᶜ v)).Nonempty
section join
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
theorem Xi_disj (hH : IsHyperprism G A C B) (hL : LocH G A C B) {i j : Fin 3} {v : V}
    (hi : v ∈ Xi G A C B i) (hj : v ∈ Xi G A C B j) : i = j := by
  rcases hi with hi | ⟨hvO, x, hxS, hxa⟩
  · rcases hj with hj | ⟨hvO, -⟩
    · exact side_eq hH hi hj
    · exact absurd (hpV_of hi) hvO
  · rcases hj with hj | ⟨-, y, hyS, hya⟩
    · exact absurd (hpV_of hj) hvO
    · obtain ⟨k, hk, -⟩ := hL v hvO
      exact (side_eq hH hxS (hk hxa)).trans (side_eq hH hyS (hk hya)).symm
theorem Xi_cover (hL : LocH G A C B) (v : V) : ∃ i, v ∈ Xi G A C B i := by
  by_cases hv : v ∈ hpV A C B
  · obtain ⟨i, hi⟩ := hv; exact ⟨i, Or.inl hi⟩
  · obtain ⟨k, hk, x, hx⟩ := hL v hv
    exact ⟨k, Or.inr ⟨hv, x, hk hx, hx⟩⟩
theorem Xi_rset {i : Fin 3} {v w : V} (hv : v ∉ hpV A C B) (hvi : v ∈ Xi G A C B i)
    (hw : w ∈ RSet G (hpV A C B)ᶜ v) : w ∈ Xi G A C B i := by
  have hwO : w ∉ hpV A C B := rset_sub hw
  rcases hvi with hvi | ⟨-, x, hxS, hxa⟩
  · exact absurd (hpV_of hvi) hv
  · right; refine ⟨hwO, x, hxS, ?_⟩; rw [rset_eq hw]; exact hxa
theorem hpS_of_adj (hH : IsHyperprism G A C B) (hL : LocH G A C B) {i j : Fin 3} (hij : i ≠ j)
    {u w : V} (hu : u ∈ Xi G A C B i) (hw : w ∈ Xi G A C B j) (h : G.Adj u w) :
    u ∈ hpS A C B i := by
  have hu0 := hu
  rcases hu with hu | ⟨huO, x, hxS, hxa⟩
  · exact hu
  · exfalso
    have huO' : u ∈ (hpV A C B)ᶜ := huO
    by_cases hwH : w ∈ hpV A C B
    · obtain ⟨k, hk, -⟩ := hL u huO
      have hwa : w ∈ attach G (hpV A C B) (RSet G (hpV A C B)ᶜ u) :=
        ⟨hwH, u, self_mem_rset huO', h⟩
      have h1 := side_eq hH hxS (hk hxa)
      subst h1
      have hwXi : w ∈ Xi G A C B i := Or.inl (hk hwa)
      exact hij (Xi_disj hH hL hwXi hw)
    · have hwr : w ∈ RSet G (hpV A C B)ᶜ u := rset_adj (self_mem_rset huO') hwH h
      exact hij (Xi_disj hH hL (Xi_rset huO hu0 hwr) hw)
theorem Xi_adj (hH : IsHyperprism G A C B) (hL : LocH G A C B) {i j : Fin 3} (hij : i ≠ j)
    {u w : V} (hu : u ∈ Xi G A C B i) (hw : w ∈ Xi G A C B j) :
    G.Adj u w ↔ (u ∈ A i ∧ w ∈ A j) ∨ (u ∈ B i ∧ w ∈ B j) := by
  constructor
  · intro h
    have h1 := hpS_of_adj hH hL hij hu hw h
    have h2 := hpS_of_adj hH hL (Ne.symm hij) hw hu h.symm
    exact (cross hH hij h1 h2).1 h
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (cross hH hij (hpS_A h1) (hpS_A h2)).2 (Or.inl ⟨h1, h2⟩)
    · exact (cross hH hij (hpS_B h1) (hpS_B h2)).2 (Or.inr ⟨h1, h2⟩)
theorem Xi_T (hH : IsHyperprism G A C B) (hL : LocH G A C B) (j : Fin 3) (c : V)
    (hc : c ∈ Xi G A C B j) : ∃ T ⊆ Xi G A C B j, c ∈ T ∧ IsConnectedSet G T ∧
      (T ∩ A j).Nonempty ∧ (T ∩ B j).Nonempty := by
  have hrT : ∀ r, IsRung G (A j) (C j) (B j) r → {v | v ∈ r} ⊆ Xi G A C B j ∧
      ({v | v ∈ r} ∩ A j).Nonempty ∧ ({v | v ∈ r} ∩ B j).Nonempty := by
    intro r hr
    have hr' := hr
    obtain ⟨-, ⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, -⟩ := hr
    exact ⟨fun v hv => Or.inl (rung_sub hH hr' hv), ⟨x, List.mem_of_mem_head? hx, hxA⟩,
      ⟨y, List.mem_of_getLast? hy, hyB⟩⟩
  have hc0 := hc
  rcases hc with hc | ⟨hcO, x, hxS, hxa⟩
  · obtain ⟨r, hr, hcr⟩ := rung_of hH hc
    obtain ⟨h1, h2, h3⟩ := hrT r hr
    exact ⟨_, h1, hcr, rung_conn hr, h2, h3⟩
  · have hcO' : c ∈ (hpV A C B)ᶜ := hcO
    obtain ⟨r, hr, hxr⟩ := rung_of hH hxS
    obtain ⟨h1, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hrT r hr
    obtain ⟨-, f, hf, hfx⟩ := hxa
    refine ⟨RSet G (hpV A C B)ᶜ c ∪ {v | v ∈ r}, ?_, Or.inl (self_mem_rset hcO'),
      conn_union_adj (rset_conn hcO') (rung_conn hr) hf hxr hfx, ⟨a, Or.inr ha.1, ha.2⟩,
      ⟨b, Or.inr hb.1, hb.2⟩⟩
    rintro w (hw | hw)
    · exact Xi_rset hcO hc0 hw
    · exact h1 hw
theorem two_join_side (hH : IsHyperprism G A C B) (hL : LocH G A C B) (i : Fin 3)
    (hodd : ∀ (p : List V) (a b : V), A i = {a} → B i = {b} → IsInducedPath G p →
      {v | v ∈ p} = Xi G A C B i → p.head? = some a → p.getLast? = some b →
      3 ≤ p.length - 1 ∧ Odd (p.length - 1)) : IsProperTwoJoin G := by
  obtain ⟨a1, ha1⟩ := (hH.1 (i + 1)).1
  obtain ⟨a2, ha2⟩ := (hH.1 (i + 2)).1
  obtain ⟨b1, hb1⟩ := (hH.1 (i + 1)).2.2
  refine ⟨Xi G A C B i, (Xi G A C B i)ᶜ, A i, B i, {v | ∃ j, j ≠ i ∧ v ∈ A j},
    {v | ∃ j, j ≠ i ∧ v ∈ B j}, disjoint_compl_right, Set.union_compl_self _, (hH.1 i).1,
    (hH.1 i).2.2, ⟨a1, i + 1, fin_ne1 i, ha1⟩, ⟨b1, i + 1, fin_ne1 i, hb1⟩, (hH.2.1 i).2.1, ?_,
    fun v hv => Or.inl (hpS_A hv), fun v hv => Or.inl (hpS_B hv), ?_, ?_, ?_,
    comp_meets (Xi_T hH hL i), ?_, hodd, ?_⟩
  · exact Set.disjoint_left.2 fun v ⟨j, _, hj⟩ ⟨k, _, hk⟩ => A_not_B hH hj hk
  · rintro v ⟨j, hj, hv⟩ hvi
    exact hj (Xi_disj hH hL (Or.inl (hpS_A hv)) hvi)
  · rintro v ⟨j, hj, hv⟩ hvi
    exact hj (Xi_disj hH hL (Or.inl (hpS_B hv)) hvi)
  · intro u hu w hw
    obtain ⟨j, hwj⟩ := Xi_cover hL w
    have hji : j ≠ i := fun h => hw (h ▸ hwj)
    rw [Xi_adj hH hL (Ne.symm hji) hu hwj]
    have e1 : (∃ k, k ≠ i ∧ w ∈ A k) ↔ w ∈ A j :=
      ⟨fun ⟨k, _, hk⟩ => by
        have := Xi_disj hH hL (Or.inl (hpS_A hk)) hwj
        subst this; exact hk, fun h => ⟨j, hji, h⟩⟩
    have e2 : (∃ k, k ≠ i ∧ w ∈ B k) ↔ w ∈ B j :=
      ⟨fun ⟨k, _, hk⟩ => by
        have := Xi_disj hH hL (Or.inl (hpS_B hk)) hwj
        subst this; exact hk, fun h => ⟨j, hji, h⟩⟩
    simp only [Set.mem_setOf_eq, e1, e2]
  · intro D hD
    apply comp_meets _ D hD
    intro c hc
    obtain ⟨j, hcj⟩ := Xi_cover hL c
    have hji : j ≠ i := fun h => hc (h ▸ hcj)
    obtain ⟨T, hT, hcT, hTc, ⟨x, hxT, hxA⟩, ⟨y, hyT, hyB⟩⟩ := Xi_T hH hL j c hcj
    exact ⟨T, fun w hw hwi => hji (Xi_disj hH hL (hT hw) hwi), hcT, hTc,
      ⟨x, hxT, j, hji, hxA⟩, ⟨y, hyT, j, hji, hyB⟩⟩
  · intro p a b hA _ _ _ _ _
    exfalso
    have h1 : a1 ∈ ({v | ∃ j, j ≠ i ∧ v ∈ A j} : Set V) := ⟨i + 1, fin_ne1 i, ha1⟩
    have h2 : a2 ∈ ({v | ∃ j, j ≠ i ∧ v ∈ A j} : Set V) := ⟨i + 2, fin_ne2 i, ha2⟩
    rw [hA, Set.mem_singleton_iff] at h1 h2
    subst h1; subst h2
    exact fin_ne12 i (side_eq hH (hpS_A (C := C) (B := B) ha1) (hpS_A ha2))
end join
theorem head_iff' {l : List V} (hnd : l.Nodup) {s : ℕ} (hs : s < l.length) :
    l.head? = some l[s] ↔ s = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
    hnd.getElem_inj_iff]
  exact eq_comm
theorem last_iff' {l : List V} (hnd : l.Nodup) {s : ℕ} (hs : s < l.length) :
    l.getLast? = some l[s] ↔ s + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj,
    hnd.getElem_inj_iff]
  omega
theorem mem_take_iff' {l : List V} {n : ℕ} {v : V} :
    v ∈ l.take n ↔ ∃ (s : ℕ) (hs : s < l.length), s < n ∧ l[s] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [List.length_take] at hs
    exact ⟨s, by omega, by omega, by simp⟩
  · rintro ⟨s, hs, hsn, rfl⟩
    exact ⟨s, by simp; omega, by simp⟩
theorem mem_drop_iff' {l : List V} {n : ℕ} {v : V} :
    v ∈ l.drop n ↔ ∃ (s : ℕ) (hs : s < l.length), n ≤ s ∧ l[s] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [List.length_drop] at hs
    exact ⟨n + s, by omega, by omega, by simp⟩
  · rintro ⟨s, hs, hsn, rfl⟩
    refine ⟨s - n, by simp; omega, ?_⟩
    simp only [List.getElem_drop]
    congr 1; omega
theorem adj_iff' {G : SimpleGraph V} {l : List V} (hl : IsInducedPath G l) {s t : ℕ}
    (hs : s < l.length) (ht : t < l.length) : G.Adj l[s] l[t] ↔ s + 1 = t ∨ t + 1 = s := by
  have := hl.2.2 ⟨s, hs⟩ ⟨t, ht⟩
  simpa using this
theorem prism_of {G : SimpleGraph V} (X : Fin 3 → Set V) (a b : Fin 3 → V)
    (hab : ∀ i, a i ≠ b i) (hdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ X i, ∀ w ∈ X j,
      (G.Adj u w ↔ (u = a i ∧ w = a j) ∨ (u = b i ∧ w = b j)))
    (Q : Fin 3 → List V) (hQ : ∀ i, IsInducedPath G (Q i) ∧ (∀ v ∈ Q i, v ∈ X i) ∧
      (Q i).head? = some (a i) ∧ (Q i).getLast? = some (b i)) : IsPrism G Q := by
  refine ⟨fun i => ⟨(hQ i).1, ?_⟩, fun i j hij x hx hx' =>
    Set.disjoint_left.1 (hdisj i j hij) ((hQ i).2.1 x hx) ((hQ j).2.1 x hx'),
    fun i j hij x hx y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := hQ i
    rcases hq : Q i with _ | ⟨x, _ | ⟨y, t⟩⟩
    · rw [hq] at h1; simp at h1
    · rw [hq] at h1 h2; simp at h1 h2; exact absurd (h1.symm.trans h2) (hab i)
    · simp
  · rw [hadj i j hij x ((hQ i).2.1 x hx) y ((hQ j).2.1 y hy), (hQ i).2.2.1, (hQ j).2.2.1,
      (hQ i).2.2.2, (hQ j).2.2.2]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem card_three [Fintype V] [DecidableEq V] (P : Fin 3 → List V) (hnd : ∀ i, (P i).Nodup)
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) (hcov : ∀ v, ∃ i, v ∈ P i) :
    Fintype.card V = (P 0).length + (P 1).length + (P 2).length := by
  have hu : (Finset.univ : Finset V) = ((P 0).toFinset ∪ (P 1).toFinset) ∪ (P 2).toFinset := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, List.mem_toFinset, true_iff]
    obtain ⟨i, hi⟩ := hcov v
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  rw [← Finset.card_univ, hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    List.toFinset_card_of_nodup (hnd 0), List.toFinset_card_of_nodup (hnd 1),
    List.toFinset_card_of_nodup (hnd 2)]
  · exact Finset.disjoint_left.2 fun x h0 h1 =>
      hdisj 0 1 (by decide) x (List.mem_toFinset.1 h0) (List.mem_toFinset.1 h1)
  · refine Finset.disjoint_left.2 fun x h0 h1 => ?_
    rcases Finset.mem_union.1 h0 with h | h
    · exact hdisj 0 2 (by decide) x (List.mem_toFinset.1 h) (List.mem_toFinset.1 h1)
    · exact hdisj 1 2 (by decide) x (List.mem_toFinset.1 h) (List.mem_toFinset.1 h1)
theorem endgame_2join {G : SimpleGraph V} (P : Fin 3 → List V) (hP : IsPrism G P)
    (hcov : ∀ v, ∃ j, v ∈ P j) (i : Fin 3) (h5 : 5 ≤ (P i).length) : IsProperTwoJoin G := by
  obtain ⟨hpath, hdisj, hcr⟩ := hP
  have hqI : IsInducedPath G (P i) := (hpath i).1
  have hnd : (P i).Nodup := hqI.2.1
  have hne : ∀ j, P j ≠ [] := fun j => (hpath j).1.1
  have hhd : ∀ j, (P j).head? = some ((P j).head (hne j)) := fun j => List.head?_eq_some_head (hne j)
  have hhdm : ∀ j, (P j).head (hne j) ∈ P j := fun j => List.head_mem (hne j)
  have hlt : ∀ j, (P j).getLast? = some ((P j).getLast (hne j)) :=
    fun j => List.getLast?_eq_some_getLast (hne j)
  have hltm : ∀ j, (P j).getLast (hne j) ∈ P j := fun j => List.getLast_mem (hne j)
  have inj : ∀ s t (hs : s < (P i).length) (ht : t < (P i).length),
      (P i)[s] = (P i)[t] ↔ s = t := fun s t hs ht => hnd.getElem_inj_iff
  have hgi : ∀ (s : ℕ) (hs : s < (P i).length), (P i)[s] ∈ P i := fun s hs => List.getElem_mem hs
  set q0 := (P i)[0]'(by omega) with hq0
  set q3 := (P i)[3]'(by omega) with hq3
  set q4 := (P i)[4]'(by omega) with hq4
  set X1 : Set V := {v | v ∈ (P i).take 4} with hX1
  set A2 : Set V := {v | ∃ j, j ≠ i ∧ (P j).head? = some v} with hA2
  have memX1 : ∀ v, v ∈ X1 ↔ ∃ (s : ℕ) (hs : s < (P i).length), s < 4 ∧ (P i)[s] = v :=
    fun v => mem_take_iff'
  have hX1i : ∀ v ∈ X1, v ∈ P i := fun v hv => List.mem_of_mem_take hv
  have hA2i : ∀ v ∈ A2, v ∉ P i := by
    rintro v ⟨j, hj, hjh⟩ hv
    exact hdisj j i hj v (List.mem_of_mem_head? hjh) hv
  have hA2l : ∀ l, l ≠ i → ∀ w ∈ P l, (w ∈ A2 ↔ (P l).head? = some w) := by
    intro l hl w hw
    constructor
    · rintro ⟨j, hj, hjh⟩
      by_cases hjl : j = l
      · subst hjl; exact hjh
      · exact absurd hw (hdisj j l hjl w (List.mem_of_mem_head? hjh))
    · intro h; exact ⟨l, hl, h⟩
  have hX1c : IsConnectedSet G X1 := by
    apply conn_of_chain
    intro k hk
    simp only [List.length_take] at hk
    simp only [List.getElem_take]
    exact (adj_iff' hqI (by omega) (by omega)).2 (Or.inl rfl)
  have hconnP : ∀ j, IsConnectedSet G {v | v ∈ P j} := fun j =>
    conn_of_chain (P j) (chain_of_ip (hpath j).1)
  have hconnD : IsConnectedSet G {v | v ∈ (P i).drop 4} := by
    apply conn_of_chain
    intro k hk
    simp only [List.length_drop] at hk
    simp only [List.getElem_drop]
    exact (adj_iff' hqI (by omega) (by omega)).2 (Or.inl (by omega))
  have h1i := fin_ne1 i
  have h2i := fin_ne2 i
  have h12 := fin_ne12 i
  have hX2 : ∀ w, w ∉ X1 ↔ w ∈ ({v | v ∈ P (i + 1)} ∪ {v | v ∈ P (i + 2)}) ∪
      {v | v ∈ (P i).drop 4} := by
    intro w
    constructor
    · intro hw
      obtain ⟨l, hl⟩ := hcov w
      rcases fin_cases3 i l with rfl | rfl | rfl
      · right
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hl
        refine mem_drop_iff'.2 ⟨t, ht, ?_, rfl⟩
        by_contra h4
        exact hw ((memX1 _).2 ⟨t, ht, by omega, rfl⟩)
      · exact Or.inl (Or.inl hl)
      · exact Or.inl (Or.inr hl)
    · rintro ((h | h) | h) hw
      · exact hdisj (i + 1) i h1i w h (hX1i w hw)
      · exact hdisj (i + 2) i h2i w h (hX1i w hw)
      · obtain ⟨t, ht, ht4, rfl⟩ := mem_drop_iff'.1 h
        obtain ⟨s, hs, hs4, he⟩ := (memX1 _).1 hw
        have := (inj s t hs ht).1 he
        omega
  have hX2c : IsConnectedSet G X1ᶜ := by
    have e : X1ᶜ = ({v | v ∈ P (i + 1)} ∪ {v | v ∈ P (i + 2)}) ∪ {v | v ∈ (P i).drop 4} := by
      ext w; exact hX2 w
    rw [e]
    have hlen := h5
    refine conn_union_adj (conn_union_adj (hconnP _) (hconnP _) (hhdm (i + 1)) (hhdm (i + 2))
      ((hcr _ _ h12 _ (hhdm _) _ (hhdm _)).2 (Or.inl ⟨hhd _, hhd _⟩)))
      hconnD (x := (P (i + 1)).getLast (hne _)) (y := (P i)[(P i).length - 1]'(by omega))
      (Or.inl (hltm _)) (mem_drop_iff'.2 ⟨_, by omega, by omega, rfl⟩) ?_
    refine (hcr _ _ h1i _ (hltm _) _ (hgi _ (by omega))).2 (Or.inr ⟨hlt _, ?_⟩)
    exact (last_iff' hnd (by omega)).2 (by omega)
  refine ⟨X1, X1ᶜ, {q0}, {q3}, A2, {q4}, disjoint_compl_right, Set.union_compl_self _,
    Set.singleton_nonempty _, Set.singleton_nonempty _, ⟨_, i + 1, h1i, hhd _⟩,
    Set.singleton_nonempty _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_singleton]
    intro h; have := (inj 0 3 _ _).1 h; omega
  · refine Set.disjoint_left.2 fun v hv hv4 => hA2i v hv ?_
    rw [Set.mem_singleton_iff.1 hv4]; exact hgi _ _
  · exact Set.singleton_subset_iff.2 ((memX1 _).2 ⟨0, _, by omega, rfl⟩)
  · exact Set.singleton_subset_iff.2 ((memX1 _).2 ⟨3, _, by omega, rfl⟩)
  · exact fun v hv hvX => hA2i v hv (hX1i v hvX)
  · refine Set.singleton_subset_iff.2 fun hvX => ?_
    obtain ⟨s, hs, hs4, he⟩ := (memX1 _).1 hvX
    have := (inj s 4 hs (by omega)).1 he
    omega
  · intro u hu w hw
    obtain ⟨s, hs, hs4, rfl⟩ := (memX1 u).1 hu
    have hw' : w ∉ X1 := hw
    obtain ⟨l, hl⟩ := hcov w
    simp only [Set.mem_singleton_iff, hq0, hq3, hq4, inj]
    by_cases hli : l = i
    · subst hli
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hl
      have ht4 : 4 ≤ t := by
        by_contra h4
        exact hw' ((memX1 _).2 ⟨t, ht, by omega, rfl⟩)
      have hA : (P l)[t] ∉ A2 := fun h => hA2i _ h (hgi _ _)
      rw [adj_iff' hqI hs ht]
      simp only [hA, and_false, false_or]
      rw [inj t 4 ht (by omega)]
      constructor
      · intro h; omega
      · rintro ⟨h1, h2⟩; omega
    · rw [hcr i l (Ne.symm hli) _ (hgi _ _) w hl, head_iff' hnd hs, last_iff' hnd hs,
        hA2l l hli w hl]
      have hw4 : w ≠ (P i)[4] := fun h => hdisj l i hli w hl (h ▸ hgi _ _)
      simp only [hw4, and_false, or_false]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact h
        · omega
      · intro h; exact Or.inl h
  · intro D hD
    rw [comp_eq_of_conn hX1c hD]
    exact ⟨⟨q0, (memX1 _).2 ⟨0, _, by omega, rfl⟩, rfl⟩,
      ⟨q3, (memX1 _).2 ⟨3, _, by omega, rfl⟩, rfl⟩⟩
  · intro D hD
    rw [comp_eq_of_conn hX2c hD]
    refine ⟨⟨_, fun h => hA2i _ ⟨i + 1, h1i, hhd _⟩ (hX1i _ h), ⟨i + 1, h1i, hhd _⟩⟩,
      ⟨q4, fun h => ?_, rfl⟩⟩
    obtain ⟨s, hs, hs4, he⟩ := (memX1 _).1 h
    have := (inj s 4 hs (by omega)).1 he
    omega
  · intro p a b _ _ hp hpX _ _
    classical
    have hpl : p.length = 4 := by
      have e : p.toFinset = ((P i).take 4).toFinset := by
        ext v
        simp only [List.mem_toFinset]
        exact Set.ext_iff.1 hpX v
      have h1 := List.toFinset_card_of_nodup hp.2.1
      have h2 := List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist 4 (P i)))
      rw [e] at h1
      rw [← h1, h2, List.length_take]
      omega
    rw [hpl]
    exact ⟨le_rfl, by decide⟩
  · intro p a b hA _ _ _ _ _
    exfalso
    have e1 : (P (i + 1)).head (hne _) ∈ A2 := ⟨i + 1, h1i, hhd _⟩
    have e2 : (P (i + 2)).head (hne _) ∈ A2 := ⟨i + 2, h2i, hhd _⟩
    rw [hA, Set.mem_singleton_iff] at e1 e2
    exact hdisj (i + 1) (i + 2) h12 _ (hhdm _) (e1.trans e2.symm ▸ hhdm _)
theorem endgame [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (X : Fin 3 → Set V) (a b : Fin 3 → V) (p : Fin 3 → List V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (hcov : ∀ v, ∃ i, v ∈ X i)
    (hab : ∀ i, a i ≠ b i)
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ X i, ∀ w ∈ X j,
      (G.Adj u w ↔ (u = a i ∧ w = a j) ∨ (u = b i ∧ w = b j)))
    (hp : ∀ i, IsInducedPath G (p i) ∧ {v | v ∈ p i} = X i ∧ (p i).head? = some (a i) ∧
      (p i).getLast? = some (b i))
    (r : List V) (hr : IsInducedPath G r) (hrX : ∀ v ∈ r, v ∈ X 0)
    (hr0 : r.head? = some (a 0)) (hr1 : r.getLast? = some (b 0)) (hre : Even (r.length - 1)) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G := by
  have hpX : ∀ i, ∀ v ∈ p i, v ∈ X i := fun i v hv => by rw [← (hp i).2.1]; exact hv
  have hP : IsPrism G p := prism_of X a b hab hdisj hadj p
    (fun i => ⟨(hp i).1, hpX i, (hp i).2.2.1, (hp i).2.2.2⟩)
  have hP' : IsPrism G ![r, p 1, p 2] := by
    refine prism_of X a b hab hdisj hadj _ (fun i => ?_)
    fin_cases i
    · exact ⟨hr, hrX, hr0, hr1⟩
    · exact ⟨(hp 1).1, hpX 1, (hp 1).2.2.1, (hp 1).2.2.2⟩
    · exact ⟨(hp 2).1, hpX 2, (hp 2).2.2.1, (hp 2).2.2.2⟩
  have e1 : Even ((p 1).length - 1) := by
    have := (SPGT.Tools.prism_parity G hG _ hP' 1 0).2 hre
    simpa using this
  have hev : ∀ i, Even ((p i).length - 1) := fun i =>
    (SPGT.Tools.prism_parity G hG p hP i 1).2 e1
  have hcovp : ∀ v, ∃ i, v ∈ p i := fun v => by
    obtain ⟨i, hi⟩ := hcov v
    exact ⟨i, by rw [← (hp i).2.1] at hi; exact hi⟩
  have hcard := card_three p (fun i => (hp i).1.2.1) hP.2.1 hcovp
  by_cases h9 : Fintype.card V = 9
  · exact Or.inl ⟨h9, p, ⟨hP, hev⟩, hcovp⟩
  · right
    have hl : ∀ i, 2 ≤ (p i).length := fun i => (hP.1 i).2
    obtain ⟨i, hi⟩ : ∃ i, 5 ≤ (p i).length := by
      by_contra hcon
      simp only [not_exists, not_le] at hcon
      obtain ⟨k0, hk0⟩ := hev 0
      obtain ⟨k1, hk1⟩ := hev 1
      obtain ⟨k2, hk2⟩ := hev 2
      have := hcon 0; have := hcon 1; have := hcon 2
      have := hl 0; have := hl 1; have := hl 2
      omega
    exact endgame_2join p hP hcovp i hi
theorem local_case [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Fin 3 → Set V} (hH : IsHyperprism G A C B) (hL : LocH G A C B) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G := by
  by_cases h : ∃ i, ∀ (p : List V) (a b : V), A i = {a} → B i = {b} → IsInducedPath G p →
      {v | v ∈ p} = Xi G A C B i → p.head? = some a → p.getLast? = some b →
      3 ≤ p.length - 1 ∧ Odd (p.length - 1)
  · obtain ⟨i, hi⟩ := h; exact Or.inr (two_join_side hH hL i hi)
  · simp only [not_exists, not_forall] at h
    choose p a b hA hB hp hpX hh hl _ using h
    obtain ⟨r, hr, hre⟩ := hH.2.2.2.2.2
    have hAa : ∀ i x, x ∈ A i ↔ x = a i := fun i x => by rw [hA i]; rfl
    have hBb : ∀ i x, x ∈ B i ↔ x = b i := fun i x => by rw [hB i]; rfl
    refine endgame hG (Xi G A C B) a b p
      (fun i j hij => Set.disjoint_left.2 fun v hi hj => hij (Xi_disj hH hL hi hj))
      (Xi_cover hL) ?_ ?_ (fun i => ⟨hp i, hpX i, hh i, hl i⟩) r hr.1 ?_ ?_ ?_ hre
    · intro i h
      exact A_not_B hH ((hAa i _).2 rfl) ((hBb i _).2 h)
    · intro i j hij u hu w hw
      rw [Xi_adj hH hL hij hu hw, hAa, hAa, hBb, hBb]
    · intro v hv; exact Or.inl (rung_sub hH hr hv)
    · obtain ⟨x, hx, hxA⟩ := hr.2.1; rw [hx, (hAa 0 x).1 hxA]
    · obtain ⟨y, hy, hyB⟩ := hr.2.2.1; rw [hy, (hBb 0 y).1 hyB]
theorem hyperprism_end_proof [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (A C B : Fin 3 → Set V) (hH : IsHyperprism G A C B)
    (hloc : ∀ F : Set V, IsConnectedSet G F → (∀ v ∈ F, v ∉ hpV A C B) →
      HLocal A C B (attach G (hpV A C B) F)) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by
  have hN : ∀ v, v ∉ hpV A C B → ∀ f ∈ RSet G (hpV A C B)ᶜ v, ∀ w, G.Adj f w →
      w ∈ RSet G (hpV A C B)ᶜ v ∨ w ∈ attach G (hpV A C B) (RSet G (hpV A C B)ᶜ v) := by
    intro v _ f hf w hw
    by_cases hwH : w ∈ hpV A C B
    · exact Or.inr ⟨hwH, f, hf, hw⟩
    · exact Or.inl (rset_adj hf hwH hw)
  by_cases hAB : ∃ v, v ∉ hpV A C B ∧
      (attach G (hpV A C B) (RSet G (hpV A C B)ᶜ v) ⊆ {x | ∃ i, x ∈ A i} ∨
       attach G (hpV A C B) (RSet G (hpV A C B)ᶜ v) ⊆ {x | ∃ i, x ∈ B i})
  · obtain ⟨v, hv, h | h⟩ := hAB
    · right; right
      have hv' : v ∈ (hpV A C B)ᶜ := hv
      refine a_case hG hH (RSet G (hpV A C B)ᶜ v) ⟨v, self_mem_rset hv'⟩ (fun w hw => rset_sub hw) ?_
      intro f hf w hw
      rcases hN v hv f hf w hw with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h h1)
    · right; right
      have hv' : v ∈ (hpV A C B)ᶜ := hv
      refine b_case hG hH (RSet G (hpV A C B)ᶜ v) ⟨v, self_mem_rset hv'⟩ (fun w hw => rset_sub hw) ?_
      intro f hf w hw
      rcases hN v hv f hf w hw with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h h1)
  · simp only [not_exists, not_and, not_or] at hAB
    have hL : LocH G A C B := by
      intro v hv
      obtain ⟨h1, h2⟩ := hAB v hv
      have hv' : v ∈ (hpV A C B)ᶜ := hv
      rcases hloc (RSet G (hpV A C B)ᶜ v) (rset_conn hv') (fun w hw => rset_sub hw) with ⟨i, hi⟩ | h | h
      · refine ⟨i, hi, ?_⟩
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        exact h1 (hne ▸ Set.empty_subset _)
      · exact absurd h h1
      · exact absurd h h2
    rcases local_case hG hH hL with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
end S10E
open StrongPerfectGraph.Main SPGT SPGT.S10
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (A C B : Fin 3 → Set V) (hH : IsHyperprism G A C B)
    (hloc : ∀ F : Set V, IsConnectedSet G F → (∀ v ∈ F, v ∉ hpV A C B) →
      HLocal A C B (attach G (hpV A C B) F)) :
    IsNineVertexEvenPrism G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G :=
  S10E.hyperprism_end_proof G hG A C B hH hloc
