-- Prove2me | solution 1 for SPGT.S13.sm_claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:51:17.45469+00:00
-- url     : https://prove2.me/submissions/0bdd26be-87ea-48f5-afb6-ccb04fea7082

import Mathlib
import Theorems.hex_bf.hex_06.Thm_SPGT_S13_sm_skew
import Theorems.hex_9a.hex_25.Thm_StrongPerfectGraph_OddPrism_connected_set_major_or_banister
import Theorems.hex_8a.hex_2e.Thm_StrongPerfectGraph_OddPrism_maximal_staircase_vertex_types
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Definitions.hex_a3.hex_73.Def_StrongPerfectGraph_OddPrism_IsThreeBreaker
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
set_option autoImplicit false
namespace SPGT.S13B
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem ip_ne {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l ≠ [] := h.1
theorem ip_nodup {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l.Nodup := h.2.1
theorem ip_adj_iff {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : G.Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.2.2 ⟨i, hi⟩ ⟨j, hj⟩
theorem ip_reverse {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem ip_reverse_iff {G : SimpleGraph V} {P : List V} :
    IsInducedPath G P.reverse ↔ IsInducedPath G P :=
  ⟨fun h => by simpa using ip_reverse h, ip_reverse⟩
theorem ip_dropLast {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length) :
    IsInducedPath G l.dropLast := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.dropLast_sublist l), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_dropLast] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_dropLast] using this
theorem ip_take {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ} (hk : 0 < k) :
    IsInducedPath G (l.take k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · exact hne h0
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_take] using this
theorem ip_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ}
    (hk : k < l.length) : IsInducedPath G (l.drop k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    have := hadj ⟨k + i, by omega⟩ ⟨k + j, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_drop] at this ⊢
    rw [this]; omega
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro x hx z hz
    simp at hz
    subst hz
    rintro rfl
    exact hw hx
  · have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj l[i] w ↔ i + 1 = l.length) := by
      intro i hi
      rw [hadj _ (List.getElem_mem hi), List.getLast?_eq_getElem?]
      constructor
      · intro h
        rw [List.getElem?_eq_getElem (by omega)] at h
        have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
        omega
      · intro h
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        congr 1
        omega
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append, List.length_singleton] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 l.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_left hil, List.getElem_append_right hjl]
      simp only [hj', Nat.sub_self, List.getElem_singleton]
      rw [key _ hil]
      omega
    · have hi' : i.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_left hjl]
      simp only [hi', Nat.sub_self, List.getElem_singleton]
      rw [G.adj_comm, key _ hjl]
      omega
    · have hi' : i.1 = l.length := by omega
      have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      simp [hi', hj']
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, List.nodup_cons.mpr ⟨hw, hnd⟩, ?_⟩
  have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj w l[i] ↔ i = 0) := by
    intro i hi
    rw [hadj _ (List.getElem_mem hi), List.head?_eq_getElem?]
    constructor
    · intro h
      rw [List.getElem?_eq_getElem (by omega)] at h
      have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
      omega
    · intro h
      subst h
      rw [List.getElem?_eq_getElem (by omega)]
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem]
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
  · simp
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [key j (by simp at hj; omega)]
    omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, key i (by simp at hi; omega)]
    omega
  · simp only [List.getElem_cons_succ]
    have := hA ⟨i, by simp at hi; omega⟩ ⟨j, by simp at hj; omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_pair {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : IsInducedPath G [x, y] := by
  refine ip_cons (ip_single G y) (by simp [h.ne]) ?_
  intro z hz
  simp at hz
  subst hz
  simp [h]
theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_mem_head? h
theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h
theorem head_ne_last_of_len {l : List V} (hnd : l.Nodup) (h2 : 2 ≤ l.length)
    {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (hnd.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega
theorem len_two_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hxz : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hxz
  · simp
theorem head_eq_getElem {l : List V} {x : V} (hx : l.head? = some x) (h : 0 < l.length) :
    l[0] = x := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at hx
  exact Option.some_inj.mp hx
theorem last_eq_getElem {l : List V} {x : V} (hx : l.getLast? = some x) (h : 0 < l.length) :
    l[l.length - 1] = x := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  exact Option.some_inj.mp hx
theorem exists_index {l : List V} {x : V} (hx : x ∈ l) : ∃ i, ∃ hi : i < l.length, l[i] = x := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, h⟩
theorem idx_inj {l : List V} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l[i] = l[j]) : i = j := (hnd.getElem_inj_iff).mp h
theorem ip_adj_mem {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {x y : V}
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hx : l[i] = x) (hy : l[j] = y) :
    G.Adj x y ↔ (i + 1 = j ∨ j + 1 = i) := by
  subst hx hy; exact ip_adj_iff h hi hj
theorem exists_max_idx (l : List V) (P : V → Prop) (h : ∃ i, ∃ hi : i < l.length, P l[i]) :
    ∃ i, ∃ hi : i < l.length, P l[i] ∧ ∀ t, ∀ ht : t < l.length, i < t → ¬ P l[t] := by
  classical
  let S := (Finset.range l.length).filter (fun t => ∃ ht : t < l.length, P l[t])
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hp⟩⟩
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨S.max' hS, hm2, hm3, fun t ht hlt hp => ?_⟩
  have : t ≤ S.max' hS := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hp⟩)
  omega
theorem exists_min_idx (l : List V) (P : V → Prop) (h : ∃ i, ∃ hi : i < l.length, P l[i]) :
    ∃ i, ∃ hi : i < l.length, P l[i] ∧ ∀ t, ∀ ht : t < l.length, t < i → ¬ P l[t] := by
  classical
  let S := (Finset.range l.length).filter (fun t => ∃ ht : t < l.length, P l[t])
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hp⟩⟩
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨S.min' hS, hm2, hm3, fun t ht hlt hp => ?_⟩
  have : S.min' hS ≤ t := S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hp⟩)
  omega
theorem ip_cons_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {v : V}
    (hv : v ∉ l) {j : ℕ} (hj : j < l.length) (hadj : G.Adj v l[j])
    (hnot : ∀ t, ∀ ht : t < l.length, j < t → ¬ G.Adj v l[t]) :
    IsInducedPath G (v :: l.drop j) := by
  refine ip_cons (ip_drop h hj) (fun hm => hv (List.drop_subset _ _ hm)) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := exists_index hx
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, List.head?_drop, List.getElem?_eq_getElem hj]
  constructor
  · intro ha
    by_cases hi0 : i = 0
    · subst hi0; simp
    · exact absurd ha (hnot (j + i) (by omega) (by omega))
  · intro he
    have := idx_inj (ip_nodup h) (by omega) hj (Option.some_inj.mp he).symm
    have hi0 : i = 0 := by omega
    subst hi0; simpa using hadj
def RW (G : SimpleGraph V) (X : Set V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ X ∧ b ∈ X)
theorem RW.refl' (G : SimpleGraph V) (X : Set V) (u : V) : RW G X u u :=
  Relation.ReflTransGen.refl
theorem RW.single' {G : SimpleGraph V} {X : Set V} {u v : V} (h : G.Adj u v) (hu : u ∈ X)
    (hv : v ∈ X) : RW G X u v :=
  Relation.ReflTransGen.single ⟨h, hu, hv⟩
theorem RW.trans' {G : SimpleGraph V} {X : Set V} {u v w : V} (h1 : RW G X u v)
    (h2 : RW G X v w) : RW G X u w :=
  Relation.ReflTransGen.trans h1 h2
theorem RW.symm' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) : RW G X v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih
theorem RW.mono' {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V} (h : RW G X u v) :
    RW G Y u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hbc.1, hXY hbc.2.1, hXY hbc.2.2⟩
theorem RW.closed' {G : SimpleGraph V} {X Y : Set V}
    (hY : ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y) {u v : V} (h : RW G X u v) (hu : u ∈ Y) :
    v ∈ Y := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hY _ ih _ hbc.2.2 hbc.1
theorem RW.mem' {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X) :
    v ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.2
theorem RW_of_walk {G : SimpleGraph V} {X : Set V} :
    ∀ {x y : X} (p : (G.induce X).Walk x y), RW G X x.1 y.1
  | _, _, .nil => Relation.ReflTransGen.refl
  | x, _, .cons (v := z) h p => Relation.ReflTransGen.head ⟨h, x.2, z.2⟩ (RW_of_walk p)
theorem reach_of_RW {G : SimpleGraph V} {X : Set V} {u v : V} (h : RW G X u v) (hu : u ∈ X)
    (hv : v ∈ X) : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    have hb : b ∈ X := hbc.2.1
    refine (ih hb).trans ?_
    have : (G.induce X).Adj ⟨b, hb⟩ ⟨c, hv⟩ := hbc.1
    exact this.reachable
theorem conn_iff_RW {G : SimpleGraph V} {X : Set V} :
    StrongPerfectGraph.Main.IsConnectedSet G X ↔ ∀ u ∈ X, ∀ v ∈ X, RW G X u v := by
  constructor
  · intro h u hu v hv
    obtain ⟨p⟩ := h u hu v hv
    exact RW_of_walk p
  · intro h u hu v hv
    exact reach_of_RW (h u hu v hv) hu hv
theorem conn_of_root {G : SimpleGraph V} {X : Set V} (x₀ : V)
    (h : ∀ v ∈ X, RW G X x₀ v) : StrongPerfectGraph.Main.IsConnectedSet G X :=
  conn_iff_RW.mpr fun u hu v hv => (h u hu).symm'.trans' (h v hv)
def compOf (G : SimpleGraph V) (X : Set V) (v : V) : Set V := {w | w ∈ X ∧ RW G X v w}
theorem compOf_sub (G : SimpleGraph V) (X : Set V) (v : V) : compOf G X v ⊆ X :=
  fun _ h => h.1
theorem self_mem_compOf {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    v ∈ compOf G X v := ⟨hv, Relation.ReflTransGen.refl⟩
theorem compOf_conn (G : SimpleGraph V) (X : Set V) (v : V) :
    StrongPerfectGraph.Main.IsConnectedSet G (compOf G X v) := by
  rw [conn_iff_RW]
  have key : ∀ w ∈ compOf G X v, RW G (compOf G X v) v w := by
    intro w hw
    obtain ⟨hwX, hr⟩ := hw
    have : ∀ y, RW G X v y → y ∈ X → RW G (compOf G X v) v y := by
      intro y hy
      induction hy with
      | refl => intro hv; exact Relation.ReflTransGen.refl
      | @tail b c hvb hbc ih =>
        intro _
        have hbX : b ∈ X := hbc.2.1
        refine Relation.ReflTransGen.tail (ih hbX) ⟨hbc.1, ⟨hbX, hvb⟩, ⟨hbc.2.2, ?_⟩⟩
        exact Relation.ReflTransGen.tail hvb hbc
    exact this w hr hwX
  intro u hu w hw
  exact (key u hu).symm'.trans' (key w hw)
theorem compOf_adj {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (hb : b ∈ X) (hab : G.Adj a b) : b ∈ compOf G X v :=
  ⟨hb, Relation.ReflTransGen.tail ha.2 ⟨hab, ha.1, hb⟩⟩
theorem compOf_RW {G : SimpleGraph V} {X : Set V} {v a b : V} (ha : a ∈ compOf G X v)
    (h : RW G X a b) : b ∈ compOf G X v :=
  ⟨h.mem' ha.1, ha.2.trans' h⟩
theorem compOf_symm {G : SimpleGraph V} {X : Set V} {v w : V} (hw : w ∈ compOf G X v)
    (hv : v ∈ X) : v ∈ compOf G X w := ⟨hv, hw.2.symm'⟩
theorem compOf_isComponent {G : SimpleGraph V} {X : Set V} {v : V} (hv : v ∈ X) :
    StrongPerfectGraph.Main.IsComponentOf G X (compOf G X v) := by
  refine ⟨⟨v, self_mem_compOf hv⟩, compOf_sub G X v, compOf_conn G X v, ?_⟩
  intro D hCD hDX hD d hd
  have := (conn_iff_RW.mp hD) v (hCD (self_mem_compOf hv)) d hd
  exact ⟨hDX hd, this.mono' hDX⟩
theorem comp_eq_of_conn {G : SimpleGraph V} {X C : Set V}
    (hX : StrongPerfectGraph.Main.IsConnectedSet G X)
    (hC : StrongPerfectGraph.Main.IsComponentOf G X C) : X ⊆ C :=
  hC.2.2.2 X hC.2.1 le_rfl hX
theorem conn_insert {G : SimpleGraph V} {F : Set V} {a f : V}
    (hF : StrongPerfectGraph.Main.IsConnectedSet G F) (hf : f ∈ F) (haf : G.Adj a f) :
    StrongPerfectGraph.Main.IsConnectedSet G (insert a F) := by
  apply conn_of_root f
  intro v hv
  rcases hv with rfl | hv
  · exact RW.single' haf.symm (Or.inr hf) (Or.inl rfl)
  · exact ((conn_iff_RW.mp hF) f hf v hv).mono' (Set.subset_insert _ _)
theorem ip_main {G : SimpleGraph V} {p : List V} (h : StrongPerfectGraph.Main.IsInducedPath G p) :
    IsInducedPath G p := h
theorem ip_to_main {G : SimpleGraph V} {p : List V} (h : IsInducedPath G p) :
    StrongPerfectGraph.Main.IsInducedPath G p := h
section strip
variable {G : SimpleGraph V} {A C B : Set V}
theorem sc_strip (h : IsStepConnected G A C B) : StrongPerfectGraph.DoubleSplit.IsStrip G A C B :=
  h.1
theorem sc_AB (h : IsStepConnected G A C B) : Disjoint A B := h.1.1
theorem sc_AC (h : IsStepConnected G A C B) : Disjoint A C := h.1.2.1
theorem sc_BC (h : IsStepConnected G A C B) : Disjoint B C := h.1.2.2.1
theorem sc_Ane (h : IsStepConnected G A C B) : A.Nonempty := h.1.2.2.2.1
theorem sc_Bne (h : IsStepConnected G A C B) : B.Nonempty := h.1.2.2.2.2.1
theorem disj_mem {X Y : Set V} (h : Disjoint X Y) {x : V} (hx : x ∈ X) (hy : x ∈ Y) : False :=
  Set.disjoint_left.mp h hx hy
theorem dsrung_reverse {p : List V} (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) :
    StrongPerfectGraph.DoubleSplit.IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨ip_to_main (ip_reverse (ip_main hp)), b, a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hb
  · rw [List.getLast?_reverse]; exact ha
  · intro v hv; exact hB v (List.mem_reverse.mp hv)
  · intro v hv; exact hA v (List.mem_reverse.mp hv)
  · intro v hv h1 h2; exact hC v (List.mem_reverse.mp hv) h2 h1
theorem strip_reverse (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) :
    StrongPerfectGraph.DoubleSplit.IsStrip G B C A := by
  obtain ⟨hAB, hAC, hBC, hA, hB, hr⟩ := h
  refine ⟨hAB.symm, hBC, hAC, hB, hA, ?_⟩
  intro v hv
  have hv' : v ∈ A ∪ B ∪ C := by
    rcases hv with (h | h) | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  obtain ⟨p, hp, hvp⟩ := hr v hv'
  exact ⟨p.reverse, dsrung_reverse hp, List.mem_reverse.mpr hvp⟩
theorem rung_reverse {p : List V} (h : IsRung G A C B p) : IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, haA, hbB, hC⟩ := h
  refine ⟨ip_reverse hp, b, a, ?_, ?_, hbB, haA, ?_⟩
  · rw [List.head?_reverse]; exact hb
  · rw [List.getLast?_reverse]; exact ha
  · intro v hv h1 h2; exact hC v (List.mem_reverse.mp hv) h2 h1
theorem step_reverse {r₁ r₂ : List V} (h : IsStep G A C B r₁ r₂) :
    IsStep G B C A r₁.reverse r₂.reverse := by
  obtain ⟨h1, h2, hd, hadj⟩ := h
  refine ⟨rung_reverse h1, rung_reverse h2, ?_, ?_⟩
  · intro x hx hx2; exact hd x (List.mem_reverse.mp hx) (List.mem_reverse.mp hx2)
  · intro x hx y hy
    rw [hadj x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)]
    simp only [List.head?_reverse, List.getLast?_reverse]
    tauto
theorem sc_reverse (h : IsStepConnected G A C B) : IsStepConnected G B C A := by
  obtain ⟨hs, hstep, hpA, hpB⟩ := h
  refine ⟨strip_reverse hs, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ A ∪ B ∪ C := by
      rcases hv with (h | h) | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    obtain ⟨r₁, r₂, hst, hm⟩ := hstep v hv'
    refine ⟨r₁.reverse, r₂.reverse, step_reverse hst, ?_⟩
    simpa [List.mem_reverse] using hm
  · intro X Y hX hY hXY hU
    obtain ⟨r₁, r₂, hst, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ := hpB X Y hX hY hXY hU
    refine ⟨r₁.reverse, r₂.reverse, step_reverse hst, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · rw [List.head?_reverse]; exact hx1
    · rw [List.head?_reverse]; exact hy2
  · intro X Y hX hY hXY hU
    obtain ⟨r₁, r₂, hst, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ := hpA X Y hX hY hXY hU
    refine ⟨r₁.reverse, r₂.reverse, step_reverse hst, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · rw [List.getLast?_reverse]; exact hx1
    · rw [List.getLast?_reverse]; exact hy2
theorem dsrung_A_head {p : List V} (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) {a : V}
    (hap : a ∈ p) (haA : a ∈ A) : p.head? = some a := by
  obtain ⟨_, a', b, ha, _, hA, _, _⟩ := h
  rw [ha, (hA a hap).mp haA]
theorem A_nbr (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) :
    ∀ a ∈ A, ∃ x ∈ B ∪ C, G.Adj a x := by
  intro a haA
  obtain ⟨hAB, hAC, hBC, _, _, hr⟩ := h
  obtain ⟨p, hp, hap⟩ := hr a (Or.inl (Or.inl haA))
  have hhead := dsrung_A_head hp hap haA
  obtain ⟨hip, a', b, ha', hb, hA, hB, hC⟩ := hp
  have haa' : a = a' := Option.some_inj.mp (hhead.symm.trans ha')
  subst haa'
  have hbp : b ∈ p := mem_of_last hb
  have hbB : b ∈ B := (hB b hbp).mpr rfl
  have hab : a ≠ b := fun e => disj_mem hAB haA (e ▸ hbB)
  have h2 := len_two_of_ne hhead hb hab
  have hp0 : p[0] = a := head_eq_getElem hhead (by omega)
  have hadj : G.Adj p[0] p[1] := (ip_adj_iff (ip_main hip) (by omega) (by omega)).mpr (Or.inl rfl)
  rw [hp0] at hadj
  refine ⟨p[1], ?_, hadj⟩
  have hne : p[1] ≠ a := fun e => hadj.ne e.symm
  by_cases h1b : p[1] = b
  · exact Or.inl (h1b ▸ hbB)
  · exact Or.inr (hC _ (List.getElem_mem _) hne h1b)
theorem B_nbr (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) :
    ∀ b ∈ B, ∃ x ∈ A ∪ C, G.Adj b x :=
  A_nbr (strip_reverse h)
theorem rung_A_head (hAB : Disjoint A B) (hAC : Disjoint A C) {p : List V} (h : IsRung G A C B p)
    {a : V} (hap : a ∈ p) (haA : a ∈ A) : p.head? = some a := by
  obtain ⟨_, a', b, ha', hb, _, hbB, hC⟩ := h
  by_cases e : a = a'
  · rw [ha', e]
  · by_cases e2 : a = b
    · exact absurd (e2 ▸ hbB) (fun hb' => disj_mem hAB haA hb')
    · exact absurd (hC a hap e e2) (fun hc => disj_mem hAC haA hc)
theorem rung_B_last (hAB : Disjoint A B) (hBC : Disjoint B C) {p : List V} (h : IsRung G A C B p)
    {b : V} (hbp : b ∈ p) (hbB : b ∈ B) : p.getLast? = some b := by
  have := rung_A_head hAB.symm hBC (rung_reverse h) (List.mem_reverse.mpr hbp) hbB
  rwa [List.head?_reverse] at this
theorem A_nonnbr (h : IsStepConnected G A C B) : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b := by
  intro a haA
  have hAB := sc_AB h; have hAC := sc_AC h
  obtain ⟨r₁, r₂, hst, hm⟩ := h.2.1 a (Or.inl (Or.inl haA))
  obtain ⟨h1, h2, _, hadj⟩ := hst
  rcases hm with hm | hm
  · have hh := rung_A_head hAB hAC h1 hm haA
    obtain ⟨_, a₂, b₂, ha₂, hb₂, ha₂A, hb₂B, _⟩ := h2
    refine ⟨b₂, hb₂B, fun hab => ?_⟩
    have := (hadj a hm b₂ (mem_of_last hb₂)).mp hab
    rcases this with ⟨_, e⟩ | ⟨e, _⟩
    · have : b₂ = a₂ := Option.some_inj.mp (e.symm.trans ha₂)
      exact disj_mem hAB ha₂A (this ▸ hb₂B)
    · obtain ⟨_, a₁, b₁, ha₁, hb₁, _, hb₁B, _⟩ := h1
      have e1 : a = b₁ := Option.some_inj.mp (e.symm.trans hb₁)
      exact disj_mem hAB haA (e1 ▸ hb₁B)
  · have hh := rung_A_head hAB hAC h2 hm haA
    obtain ⟨_, a₁, b₁, ha₁, hb₁, ha₁A, hb₁B, _⟩ := h1
    refine ⟨b₁, hb₁B, fun hab => ?_⟩
    have := (hadj b₁ (mem_of_last hb₁) a hm).mp hab.symm
    rcases this with ⟨e, _⟩ | ⟨_, e⟩
    · have : b₁ = a₁ := Option.some_inj.mp (e.symm.trans ha₁)
      exact disj_mem hAB ha₁A (this ▸ hb₁B)
    · obtain ⟨_, a₂, b₂, ha₂, hb₂, _, hb₂B, _⟩ := h2
      have e1 : a = b₂ := Option.some_inj.mp (e.symm.trans hb₂)
      exact disj_mem hAB haA (e1 ▸ hb₂B)
theorem B_nonnbr (h : IsStepConnected G A C B) : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj b a :=
  A_nonnbr (sc_reverse h)
theorem A_two (h : IsStepConnected G A C B) (a : V) (ha : a ∈ A) : ∃ a' ∈ A, a' ≠ a := by
  have hAB := sc_AB h; have hAC := sc_AC h
  obtain ⟨r₁, r₂, hst, _⟩ := h.2.1 a (Or.inl (Or.inl ha))
  obtain ⟨h1, h2, hd, _⟩ := hst
  obtain ⟨_, a₁, _, ha₁, _, ha₁A, _, _⟩ := h1
  obtain ⟨_, a₂, _, ha₂, _, ha₂A, _, _⟩ := h2
  have hne : a₁ ≠ a₂ := fun e => hd a₁ (mem_of_head ha₁) (e ▸ mem_of_head ha₂)
  by_cases e : a₁ = a
  · exact ⟨a₂, ha₂A, fun e2 => hne (e.trans e2.symm)⟩
  · exact ⟨a₁, ha₁A, e⟩
theorem B_conn (h : IsStepConnected G A C B) :
    StrongPerfectGraph.Main.IsConnectedSet G B := by
  obtain ⟨b₀, hb₀⟩ := sc_Bne h
  have hAB := sc_AB h; have hBC := sc_BC h
  by_contra hc
  set X := {b | b ∈ B ∧ RW G B b₀ b} with hXdef
  have hY : ({b | b ∈ B ∧ ¬ RW G B b₀ b} : Set V).Nonempty := by
    by_contra hY
    apply hc
    apply conn_of_root b₀
    intro v hv
    by_contra hr
    exact hY ⟨v, hv, hr⟩
  obtain ⟨r₁, r₂, hst, ⟨x, hx, hx1⟩, ⟨y, hy, hy2⟩⟩ := h.2.2.2 X {b | b ∈ B ∧ ¬ RW G B b₀ b}
    ⟨b₀, hb₀, RW.refl' G B b₀⟩ hY
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
    (by
      ext v; constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hv
        by_cases hr : RW G B b₀ v
        · exact Or.inl ⟨hv, hr⟩
        · exact Or.inr ⟨hv, hr⟩)
  have hxy : G.Adj x y := (hst.2.2.2 x (mem_of_last hx1) y (mem_of_last hy2)).mpr (Or.inr ⟨hx1, hy2⟩)
  exact hy.2 (hx.2.trans' (RW.single' hxy hx.1 hy.1))
theorem dsrung_tail_RW (h : StrongPerfectGraph.DoubleSplit.IsStrip G A C B) {p : List V}
    (hp : StrongPerfectGraph.DoubleSplit.IsRung G A C B p) {b : V} (hb : p.getLast? = some b) :
    ∀ k, ∀ hk : k < p.length, 1 ≤ k → RW G (B ∪ C) p[k] b := by
  obtain ⟨hAB, hAC, hBC, _, _, _⟩ := h
  obtain ⟨hip, a, b', ha, hb', hA, hB, hC⟩ := hp
  have hbb : b' = b := Option.some_inj.mp (hb'.symm.trans hb)
  subst hbb
  have hpos : 0 < p.length := List.length_pos_iff.mpr hip.1
  have hlast := last_eq_getElem hb' hpos
  have h0 := head_eq_getElem ha hpos
  have hnd := ip_nodup (ip_main hip)
  have mem : ∀ k, ∀ hk : k < p.length, 1 ≤ k → p[k] ∈ B ∪ C := by
    intro k hk h1
    have hne : p[k] ≠ a := by
      intro e; rw [← h0] at e; have := idx_inj hnd hk (by omega) e; omega
    by_cases e : p[k] = b'
    · exact Or.inl ((hB _ (List.getElem_mem _)).mpr e)
    · exact Or.inr (hC _ (List.getElem_mem _) hne e)
  intro k
  induction' hd : p.length - 1 - k with d ih generalizing k
  · intro hk _
    have : k = p.length - 1 := by omega
    subst this; rw [hlast]; exact RW.refl' G _ _
  · intro hk h1
    have hk1 : k + 1 < p.length := by omega
    have hadj : G.Adj p[k] p[k+1] :=
      (ip_adj_iff (ip_main hip) hk hk1).mpr (Or.inl rfl)
    exact (RW.single' hadj (mem k hk h1) (mem (k+1) hk1 (by omega))).trans'
      (ih (k+1) (by omega) hk1 (by omega))
theorem BC_conn (h : IsStepConnected G A C B) :
    StrongPerfectGraph.Main.IsConnectedSet G (B ∪ C) := by
  obtain ⟨b₀, hb₀⟩ := sc_Bne h
  have hB := conn_iff_RW.mp (B_conn h)
  have hs := sc_strip h
  apply conn_of_root b₀
  intro v hv
  rcases hv with hv | hv
  · exact (hB b₀ hb₀ v hv).mono' Set.subset_union_left
  · obtain ⟨p, hp, hvp⟩ := hs.2.2.2.2.2 v (Or.inr hv)
    obtain ⟨hip, a, b, ha, hb, hA, hBi, hC⟩ := hp
    have hbB : b ∈ B := (hBi b (mem_of_last hb)).mpr rfl
    obtain ⟨k, hk, rfl⟩ := exists_index hvp
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      have hpos : 0 < p.length := by omega
      have := head_eq_getElem ha hpos
      exact disj_mem (sc_AC h) ((hA _ (List.getElem_mem _)).mpr this) hv
    have := dsrung_tail_RW hs ⟨hip, a, b, ha, hb, hA, hBi, hC⟩ hb k hk hk1
    exact ((hB b₀ hb₀ b hbB).mono' Set.subset_union_left).trans' this.symm'
theorem S_conn (h : IsStepConnected G A C B) :
    StrongPerfectGraph.Main.IsConnectedSet G (A ∪ B ∪ C) := by
  obtain ⟨b₀, hb₀⟩ := sc_Bne h
  have hBC := conn_iff_RW.mp (BC_conn h)
  have sub : B ∪ C ⊆ A ∪ B ∪ C := by
    intro x hx; rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  apply conn_of_root b₀
  intro v hv
  rcases hv with (hv | hv) | hv
  · obtain ⟨x, hx, hax⟩ := A_nbr (sc_strip h) v hv
    exact ((hBC b₀ (Or.inl hb₀) x hx).mono' sub).trans'
      (RW.single' hax.symm (sub hx) (Or.inl (Or.inl hv)))
  · exact (hBC b₀ (Or.inl hb₀) v (Or.inl hv)).mono' sub
  · exact (hBC b₀ (Or.inl hb₀) v (Or.inr hv)).mono' sub
end strip
section stair
variable {G : SimpleGraph V} {A C B : Set V}
theorem uBA (A C B : Set V) : B ∪ A ∪ C = A ∪ B ∪ C := by rw [Set.union_comm B A]
theorem leftStar_rev {v : V} : IsLeftStar G B C A v ↔ IsRightStar G A C B v := by
  unfold IsLeftStar IsRightStar
  rw [uBA]
theorem rightStar_rev {v : V} : IsRightStar G B C A v ↔ IsLeftStar G A C B v := by
  unfold IsLeftStar IsRightStar
  rw [uBA]
theorem major_rev {r : List V} {v : V} : IsMajor G B C A r.reverse v ↔ IsMajor G A C B r v := by
  unfold IsMajor
  rw [uBA]
  simp only [List.mem_reverse]
  tauto
theorem banister_reverse {r : List V} (h : IsBanister G A C B r) :
    IsBanister G B C A r.reverse := by
  obtain ⟨hp, hS, a, b, ha, hb, hla, hrb, hint⟩ := h
  refine ⟨ip_reverse hp, ?_, b, a, ?_, ?_, leftStar_rev.mpr hrb, rightStar_rev.mpr hla, ?_⟩
  · intro x hx; rw [uBA]; exact hS x (List.mem_reverse.mp hx)
  · rw [List.head?_reverse]; exact hb
  · rw [List.getLast?_reverse]; exact ha
  · intro x hx h1 h2 s hs; rw [uBA] at hs; exact hint x (List.mem_reverse.mp hx) h2 h1 s hs
theorem staircase_reverse {r : List V} (h : IsStaircase G A C B r) :
    IsStaircase G B C A r.reverse :=
  ⟨sc_reverse h.1, banister_reverse h.2.1, by simpa using h.2.2⟩
theorem maximal_reverse {r : List V} (h : IsMaximalStaircase G A C B r) :
    IsMaximalStaircase G B C A r.reverse := by
  refine ⟨staircase_reverse h.1, ?_⟩
  rintro ⟨A', C', B', r', hs, hBA, hAB, hCC, hss⟩
  apply h.2
  refine ⟨B', C', A', r'.reverse, staircase_reverse hs, hAB, hBA, hCC, ?_⟩
  rw [uBA] at hss
  rw [uBA A' C' B']
  exact hss
theorem strongly_reverse {r : List V} (h : IsStronglyMaximalStaircase G A C B r) :
    IsStronglyMaximalStaircase G B C A r.reverse := by
  refine ⟨maximal_reverse h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inl h2
  · right
    rintro ⟨A', C', B', r', hs, hss⟩
    exact h2 ⟨A', C', B', r', hs, by rw [uBA] at hss; exact hss⟩
theorem banister_data {r : List V} (h : IsBanister G A C B r) :
    ∃ a₀ b₀, r.head? = some a₀ ∧ r.getLast? = some b₀ ∧ IsLeftStar G A C B a₀ ∧
      IsRightStar G A C B b₀ ∧ (∀ x ∈ r, x ∉ A ∪ B ∪ C) ∧
      (∀ x ∈ r, x ≠ a₀ → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) := by
  obtain ⟨_, hS, a, b, ha, hb, hla, hrb, hint⟩ := h
  exact ⟨a, b, ha, hb, hla, hrb, hS, hint⟩
theorem leftStar_not_rightStar (hA : A.Nonempty) {v : V} (h1 : IsLeftStar G A C B v)
    (h2 : IsRightStar G A C B v) : False := by
  obtain ⟨a, ha⟩ := hA
  exact h2.2.2 a (Or.inl ha) (h1.2.1 a ha)
end stair
end SPGT.S13B
namespace SPGT.S13B
open StrongPerfectGraph.OddPrism
theorem c1_Q {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hK4 : ¬ AppearsIn K4 G) (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (hK : IsMaximalStaircase G A C B r)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFH : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ IsLeftStar G A C B f ∧ ¬ IsRightStar G A C B f ∧
      ¬ IsMajor G A C B r f)
    (a' : V) (ha' : IsLeftStar G A C B a') (f₀ : V) (hf₀ : f₀ ∈ F) (haf : G.Adj a' f₀)
    (hatt : ∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s) : False := by
  have hAne := sc_Ane hK.1.1
  have hsub : insert a' F ⊆ (A ∪ B ∪ C)ᶜ := by
    intro x hx
    rcases hx with rfl | hx
    · exact ha'.1
    · exact (hFH x hx).1
  have hc := conn_insert hFconn hf₀ haf
  obtain ⟨f, hf, s, hs, hfs⟩ := hatt
  rcases connected_set_major_or_banister G hG hK4 hprism h1 A C B r hK (insert a' F) hsub hc
      ⟨a', Set.mem_insert _ _, ha'⟩ ⟨s, hs, f, Set.mem_insert_of_mem _ hf, hfs.symm⟩ with
    ⟨v, hv, hM⟩ | ⟨R, hR, hRF⟩
  · rcases hv with rfl | hv
    · obtain ⟨b, hb, hvb⟩ := hM.2.2.2.1
      exact ha'.2.2 b (Or.inl hb) hvb
    · exact (hFH v hv).2.2.2 hM
  · obtain ⟨a, b, ha, hb, _, hrb, _, _⟩ := banister_data hR
    rcases hRF b (mem_of_last hb) with e | hbF
    · rw [e] at hrb; exact leftStar_not_rightStar hAne ha' hrb
    · exact (hFH b hbF).2.2.1 hrb
theorem c1_R {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (A C B : Set V) (r : List V) (hK : IsStaircase G A C B r)
    (F : Set V) (hFne : F.Nonempty)
    (hFH : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ IsLeftStar G A C B f ∧ ¬ IsRightStar G A C B f ∧
      ¬ ∀ x ∈ A ∪ B, G.Adj f x)
    (hFcl : ∀ f ∈ F, ∀ w, G.Adj f w → w ∉ A ∪ B ∪ C → ¬ IsLeftStar G A C B w →
      ¬ IsRightStar G A C B w → ¬ (∀ x ∈ A ∪ B, G.Adj w x) → w ∈ F)
    (hnB : ¬ ∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s)
    (hnR : ¬ ∃ f ∈ F, ∃ w, G.Adj f w ∧ IsRightStar G A C B w) : False := by
  obtain ⟨a₀, b₀, _, _, ha₀, _, _, _⟩ := banister_data hK.2.1
  refine SPGT.S13.sm_skew G hG hbsp A C B hK.1 a₀ ha₀ F hFne
    (fun f hf => ⟨(hFH f hf).1, (hFH f hf).2.1, (hFH f hf).2.2.2⟩)
    (fun f hf s hs hfs => hnB ⟨f, hf, s, hs, hfs⟩) ?_
  intro f hf w hfw hwF
  by_cases hwS : w ∈ A ∪ B ∪ C
  · left
    rcases hwS with (h | h) | h
    · exact h
    · exact absurd ⟨f, hf, w, Or.inl h, hfw⟩ hnB
    · exact absurd ⟨f, hf, w, Or.inr h, hfw⟩ hnB
  by_cases hl : IsLeftStar G A C B w
  · exact Or.inr (Or.inl hl)
  by_cases hr : IsRightStar G A C B w
  · exact absurd ⟨f, hf, w, hfw, hr⟩ hnR
  by_cases hn : ∀ x ∈ A ∪ B, G.Adj w x
  · exact Or.inr (Or.inr ⟨hwS, hn⟩)
  exact absurd (hFcl f hf w hfw hwS hl hr hn) hwF
theorem c1_notMajor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hK4 : ¬ AppearsIn K4 G) (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (h3 : ¬ HasThreeBreaker G)
    (A C B : Set V) (r : List V) (hK : IsStronglyMaximalStaircase G A C B r)
    (v : V) (hvS : v ∉ A ∪ B ∪ C) (hvN : ¬ ∀ x ∈ A ∪ B, G.Adj v x) :
    ¬ IsMajor G A C B r v := by
  intro hM
  obtain ⟨a₀, b₀, ha₀, hb₀, _, _, _, _⟩ := banister_data hK.1.1.2.1
  have h121 := maximal_staircase_vertex_types G hG hK4 hprism h1 A C B r a₀ b₀ hK.1 ha₀ hb₀ v
    hvS hM.2.1
  obtain ⟨_, _, hmaj⟩ := h121
  rcases hmaj hM with hL | hR | hC
  · 
    have hA : ∀ a ∈ A, G.Adj v a := fun a ha => hL.2.2 a (Or.inl ha)
    have : ∃ b ∈ B, ¬ G.Adj v b := by
      by_contra hc; push Not at hc
      exact hvN fun x hx => hx.elim (hA x) (hc x)
    apply h3
    refine ⟨B, C, A, r.reverse, v, strongly_reverse hK, by rw [uBA]; exact hvS,
      by simpa using hM.2.1, hA, this, hM.2.2.2.1⟩
  · have hB : ∀ b ∈ B, G.Adj v b := fun b hb => hR.2.2 b (Or.inl hb)
    have : ∃ a ∈ A, ¬ G.Adj v a := by
      by_contra hc; push Not at hc
      exact hvN fun x hx => hx.elim (hc x) (hB x)
    exact h3 ⟨A, C, B, r, v, hK, hvS, hM.2.1, hB, this, hM.2.2.1⟩
  · exact hvN hC.2.2.1
end SPGT.S13B
open SPGT.S13B StrongPerfectGraph.OddPrism in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hK4 : ¬ StrongPerfectGraph.OddPrism.AppearsIn StrongPerfectGraph.OddPrism.K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G)
    (h1 : ¬ StrongPerfectGraph.OddPrism.HasOneBreaker G)
    (h3 : ¬ StrongPerfectGraph.OddPrism.HasThreeBreaker G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (A C B : Set V) (r : List V)
    (hK : StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r)
    (F : Set V)
    (hFH : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B f ∧
      ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B f ∧ ¬ ∀ x ∈ A ∪ B, G.Adj f x)
    (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFcl : ∀ f ∈ F, ∀ w, G.Adj f w → w ∉ A ∪ B ∪ C → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w →
      ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w → ¬ (∀ x ∈ A ∪ B, G.Adj w x) → w ∈ F) :
    (∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s) ∨
    ((∀ f ∈ F, ∀ w, G.Adj f w → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w ∧
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w) ∧
      (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∧ (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s)) := by
  by_cases hatt : ∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s
  · exact Or.inl hatt
  right
  push Not at hatt
  obtain ⟨f₁, hf₁, s₁, hs₁, hfs₁⟩ := hatt
  have hFne : F.Nonempty := ⟨f₁, hf₁⟩
  have hKr := strongly_reverse hK
  have hU : B ∪ A = A ∪ B := Set.union_comm B A
  have hnM : ∀ f ∈ F, ¬ IsMajor G A C B r f := fun f hf =>
    c1_notMajor G hG hK4 hprism h1 h3 A C B r hK f (hFH f hf).1 (hFH f hf).2.2.2
  have Qo : (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s) → ¬ ∃ f ∈ F, ∃ w, G.Adj f w ∧ IsLeftStar G A C B w := by
    rintro hB ⟨f, hf, w, hfw, hw⟩
    exact c1_Q G hG hK4 hprism h1 A C B r hK.1 F hFconn
      (fun g hg => ⟨(hFH g hg).1, (hFH g hg).2.1, (hFH g hg).2.2.1, hnM g hg⟩) w hw f hf hfw.symm hB
  have Qr : (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) → ¬ ∃ f ∈ F, ∃ w, G.Adj f w ∧ IsRightStar G A C B w := by
    rintro hA ⟨f, hf, w, hfw, hw⟩
    refine c1_Q G hG hK4 hprism h1 B C A r.reverse hKr.1 F hFconn
      (fun g hg => ⟨by rw [uBA]; exact (hFH g hg).1, fun h => (hFH g hg).2.2.1 (leftStar_rev.mp h),
        fun h => (hFH g hg).2.1 (rightStar_rev.mp h), fun h => hnM g hg (major_rev.mp h)⟩)
      w (leftStar_rev.mpr hw) f hf hfw.symm hA
  have Ro : (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s) ∨ ∃ f ∈ F, ∃ w, G.Adj f w ∧ IsRightStar G A C B w := by
    by_contra hc; push Not at hc
    exact c1_R G hG hbsp A C B r hK.1.1 F hFne hFH hFcl (by push Not; exact hc.1)
      (by push Not; exact hc.2)
  have Rr : (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∨ ∃ f ∈ F, ∃ w, G.Adj f w ∧ IsLeftStar G A C B w := by
    by_contra hc; push Not at hc
    refine c1_R G hG hbsp B C A r.reverse hKr.1.1 F hFne
      (fun g hg => ⟨by rw [uBA]; exact (hFH g hg).1, fun h => (hFH g hg).2.2.1 (leftStar_rev.mp h),
        fun h => (hFH g hg).2.1 (rightStar_rev.mp h), by rw [hU]; exact (hFH g hg).2.2.2⟩)
      (fun g hg w hgw h1' h2' h3' h4' => hFcl g hg w hgw (by rw [uBA] at h1'; exact h1')
        (fun h => h3' (rightStar_rev.mpr h)) (fun h => h2' (leftStar_rev.mpr h))
        (by rw [hU] at h4'; exact h4'))
      (by push Not; exact hc.1) ?_
    push Not
    intro f hf w hfw hw
    exact hc.2 f hf w hfw (rightStar_rev.mp hw)
  have hAB : (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∨ (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s) := by
    rcases hs₁ with (h | h) | h
    · exact Or.inl ⟨f₁, hf₁, s₁, Or.inl h, hfs₁⟩
    · exact Or.inr ⟨f₁, hf₁, s₁, Or.inl h, hfs₁⟩
    · exact Or.inl ⟨f₁, hf₁, s₁, Or.inr h, hfs₁⟩
  have hA : ∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s := by
    rcases hAB with h | h
    · exact h
    · exact Rr.resolve_right (Qo h)
  have hB : ∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s := Ro.resolve_right (Qr hA)
  refine ⟨fun f hf w hfw => ⟨fun hw => Qo hB ⟨f, hf, w, hfw, hw⟩,
    fun hw => Qr hA ⟨f, hf, w, hfw, hw⟩⟩, hA, hB⟩
