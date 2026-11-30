-- Prove2me | solution 1 for SPGT.S13.sm_CD_empty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:25.53766+00:00
-- url     : https://prove2.me/submissions/63f9d6aa-53ce-4f18-b910-6a3dfa8b3092

import Mathlib
import Theorems.hex_8b.hex_e4.Thm_SPGT_Tools_lemma_2_1
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_e5.hex_db.Thm_StrongPerfectGraph_OddPrism_banister_rung_odd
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
theorem path_RW {G : SimpleGraph V} {X : Set V} {l : List V} (h : IsInducedPath G l) (lo : ℕ) :
    ∀ i (hi : i < l.length) (hlo : lo ≤ i),
      (∀ j (hj : j < l.length), lo ≤ j → j ≤ i → l[j] ∈ X) → RW G X l[lo] l[i] := by
  intro i
  induction i with
  | zero =>
    intro hi hlo _
    have : lo = 0 := by omega
    subst this; exact RW.refl' G X _
  | succ i ih =>
    intro hi hlo hX
    by_cases h0 : lo = i + 1
    · subst h0; exact RW.refl' G X _
    have hadj : G.Adj l[i] l[i+1] := (ip_adj_iff h (by omega) hi).mpr (Or.inl rfl)
    exact (ih (by omega) (by omega) fun j hj h1 h2 => hX j hj h1 (by omega)).trans'
      (RW.single' hadj (hX i (by omega) (by omega) (by omega)) (hX (i+1) hi (by omega) le_rfl))
end SPGT.S13B
namespace SPGT.S13B
open StrongPerfectGraph.OddPrism
section ext
variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}
theorem step_symm {r₁ r₂ : List V} (h : IsStep G A C B r₁ r₂) : IsStep G A C B r₂ r₁ := by
  obtain ⟨h1, h2, hd, hadj⟩ := h
  refine ⟨h2, h1, fun x hx hx1 => hd x hx1 hx, fun x hx y hy => ?_⟩
  rw [G.adj_comm, hadj y hy x hx]
  tauto
theorem rung_mono {A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B') {p : List V}
    (h : IsRung G A C B p) : IsRung G A' C B' p := by
  obtain ⟨hp, a, b, ha, hb, haA, hbB, hC⟩ := h
  exact ⟨hp, a, b, ha, hb, hA haA, hB hbB, hC⟩
theorem step_mono {A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B') {r₁ r₂ : List V}
    (h : IsStep G A C B r₁ r₂) : IsStep G A' C B' r₁ r₂ :=
  ⟨rung_mono hA hB h.1, rung_mono hA hB h.2.1, h.2.2.1, h.2.2.2⟩
theorem pair_rung {A' B' : Set V} {u w : V} (huw : G.Adj u w) (hu : u ∈ A') (hw : w ∈ B') :
    IsRung G A' C B' [u, w] := by
  refine ⟨ip_pair huw, u, w, rfl, rfl, hu, hw, ?_⟩
  intro v hv h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact absurd rfl h1
  · exact absurd rfl h2
theorem pair_step {A' B' : Set V} {a x y b : V} (ha : a ∈ A') (hx : x ∈ A') (hy : y ∈ B')
    (hb : b ∈ B') (hay : G.Adj a y) (hxb : G.Adj x b) (hax : G.Adj a x) (hyb : G.Adj y b)
    (hab : ¬ G.Adj a b) (hxy : ¬ G.Adj y x)
    (d1 : a ≠ x) (d2 : a ≠ b) (d3 : y ≠ x) (d4 : y ≠ b) :
    IsStep G A' C B' [a, y] [x, b] := by
  refine ⟨pair_rung hay ha hy, pair_rung hxb hx hb, ?_, ?_⟩
  · intro v hv hv2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hv2
    rcases hv with rfl | rfl <;> rcases hv2 with h | h <;> simp_all
  · intro u hu w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · simp [hax]
    · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
      constructor
      · intro h; exact absurd h hab
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · subst h; exact absurd hxb (G.irrefl)
        · subst h; exact absurd hay (G.irrefl)
    · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
      constructor
      · intro h; exact absurd h hxy
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · subst h; exact absurd hay (G.irrefl)
        · subst h; exact absurd hxb (G.irrefl)
    · simp [hyb]
theorem ext_staircase {r : List V} (hK : IsStaircase G A C B r) {x y a₁ b₂ a₀ b₀ : V}
    (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀)
    (hxS : x ∉ A ∪ B ∪ C) (hyS : y ∉ A ∪ B ∪ C) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxc : ∀ z ∈ A ∪ B, G.Adj x z) (hyc : ∀ z ∈ A ∪ B, G.Adj y z)
    (ha₁ : a₁ ∈ A) (hb₂ : b₂ ∈ B) (hab : ¬ G.Adj a₁ b₂)
    (hxa₀ : G.Adj x a₀) (hxb₀ : ¬ G.Adj x b₀) (hyb₀ : G.Adj y b₀) (hya₀ : ¬ G.Adj y a₀)
    (hxr : x ∉ r) (hyr : y ∉ r)
    (hintxy : ∀ v ∈ r, v ≠ a₀ → v ≠ b₀ → ¬ G.Adj v x ∧ ¬ G.Adj v y) :
    IsStaircase G (insert x A) C (insert y B) r := by
  obtain ⟨hsc, hban, hlen⟩ := hK
  have hAB := sc_AB hsc; have hAC := sc_AC hsc; have hBC := sc_BC hsc
  have hxA : x ∉ A := fun h => hxS (Or.inl (Or.inl h))
  have hxB : x ∉ B := fun h => hxS (Or.inl (Or.inr h))
  have hxC : x ∉ C := fun h => hxS (Or.inr h)
  have hyA : y ∉ A := fun h => hyS (Or.inl (Or.inl h))
  have hyB : y ∉ B := fun h => hyS (Or.inl (Or.inr h))
  have hyC : y ∉ C := fun h => hyS (Or.inr h)
  have hA' : A ⊆ insert x A := Set.subset_insert _ _
  have hB' : B ⊆ insert y B := Set.subset_insert _ _
  have hxa₁ : G.Adj a₁ x := (hxc a₁ (Or.inl ha₁)).symm
  have hyb₂ : G.Adj y b₂ := hyc b₂ (Or.inr hb₂)
  have hya₁ : G.Adj a₁ y := (hyc a₁ (Or.inl ha₁)).symm
  have hxb₂ : G.Adj x b₂ := hxc b₂ (Or.inr hb₂)
  have d1 : a₁ ≠ x := fun e => hxA (e ▸ ha₁)
  have d2 : a₁ ≠ b₂ := fun e => disj_mem hAB ha₁ (e ▸ hb₂)
  have d4 : y ≠ b₂ := fun e => hyB (e ▸ hb₂)
  have hstep : IsStep G (insert x A) C (insert y B) [a₁, y] [x, b₂] :=
    pair_step (Set.mem_insert_of_mem _ ha₁) (Set.mem_insert _ _) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ hb₂) hya₁ hxb₂ hxa₁ hyb₂ hab (fun h => hnxy h.symm) d1 d2
      (Ne.symm hxy) d4
  have rungS : ∀ p, StrongPerfectGraph.DoubleSplit.IsRung G A C B p → ∀ v ∈ p, v ∈ A ∪ B ∪ C := by
    intro p hp v hv
    obtain ⟨_, a, b, _, _, hA, hB, hC⟩ := hp
    by_cases h1 : v = a
    · exact Or.inl (Or.inl ((hA v hv).mpr h1))
    by_cases h2 : v = b
    · exact Or.inl (Or.inr ((hB v hv).mpr h2))
    exact Or.inr (hC v hv h1 h2)
  refine ⟨⟨⟨?_, ?_, ?_, ⟨x, Set.mem_insert _ _⟩, ⟨y, Set.mem_insert _ _⟩, ?_⟩, ?_, ?_, ?_⟩, ?_, hlen⟩
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · exact hxy h2
    · exact hxB h2
    · exact hyA (h2 ▸ h1)
    · exact disj_mem hAB h1 h2
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases h1 with rfl | h1
    · exact hxC h2
    · exact disj_mem hAC h1 h2
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases h1 with rfl | h1
    · exact hyC h2
    · exact disj_mem hBC h1 h2
  · intro v hv
    have hv' : v = x ∨ v = y ∨ v ∈ A ∪ B ∪ C := by
      rcases hv with (h | h) | h
      · rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · rcases h with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hv' with rfl | rfl | hv'
    · refine ⟨[v, b₂], ⟨ip_to_main (ip_pair hxb₂), v, b₂, rfl, rfl, ?_, ?_, ?_⟩, by simp⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp
        · simp only [Set.mem_insert_iff]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd h (fun h' => disj_mem hAB h' hb₂)
          · intro h; exact Or.inl h
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp only [Set.mem_insert_iff]
          constructor
          · rintro (h | h)
            · exact absurd h hxy
            · exact absurd h hxB
          · intro h; exact absurd h (fun e => hxb₂.ne e)
        · simp [hb₂]
      · intro w hw h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    · refine ⟨[a₁, v], ⟨ip_to_main (ip_pair hya₁), a₁, v, rfl, rfl, ?_, ?_, ?_⟩, by simp⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp [ha₁]
        · simp only [Set.mem_insert_iff]
          constructor
          · rintro (h | h)
            · exact absurd h.symm hxy
            · exact absurd h hyA
          · intro h; exact absurd h.symm (fun e => hya₁.ne e)
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp only [Set.mem_insert_iff]
          constructor
          · rintro (h | h)
            · exact absurd h (fun e => hya₁.ne e)
            · exact absurd h (fun h' => disj_mem hAB ha₁ h')
          · intro h; exact absurd h (fun e => hya₁.ne e)
        · simp
      · intro w hw h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    · obtain ⟨p, hp, hvp⟩ := hsc.1.2.2.2.2.2 v hv'
      refine ⟨p, ?_, hvp⟩
      obtain ⟨hip, a, b, ha, hb, hA, hB, hC⟩ := hp
      refine ⟨hip, a, b, ha, hb, ?_, ?_, hC⟩
      · intro w hw
        have hwS := rungS p ⟨hip, a, b, ha, hb, hA, hB, hC⟩ w hw
        rw [Set.mem_insert_iff, ← hA w hw]
        constructor
        · rintro (rfl | h)
          · exact absurd hwS hxS
          · exact h
        · exact Or.inr
      · intro w hw
        have hwS := rungS p ⟨hip, a, b, ha, hb, hA, hB, hC⟩ w hw
        rw [Set.mem_insert_iff, ← hB w hw]
        constructor
        · rintro (rfl | h)
          · exact absurd hwS hyS
          · exact h
        · exact Or.inr
  · intro v hv
    have hv' : v = x ∨ v = y ∨ v ∈ A ∪ B ∪ C := by
      rcases hv with (h | h) | h
      · rcases h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · rcases h with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hv' with rfl | rfl | hv'
    · exact ⟨_, _, hstep, Or.inr (by simp)⟩
    · exact ⟨_, _, hstep, Or.inl (by simp)⟩
    · obtain ⟨r₁, r₂, hs, hm⟩ := hsc.2.1 v hv'
      exact ⟨r₁, r₂, step_mono hA' hB' hs, hm⟩
  · intro X Y hX hY hXY hU
    by_cases hX0 : (X ∩ A).Nonempty
    · by_cases hY0 : (Y ∩ A).Nonempty
      · obtain ⟨r₁, r₂, hs, ⟨u, hu, hu1⟩, ⟨w, hw, hw2⟩⟩ := hsc.2.2.1 (X ∩ A) (Y ∩ A) hX0 hY0
          (Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left hXY)
          (by rw [← Set.union_inter_distrib_right, hU]; ext z; simp; tauto)
        exact ⟨r₁, r₂, step_mono hA' hB' hs, ⟨u, hu.1, hu1⟩, ⟨w, hw.1, hw2⟩⟩
      · 
        obtain ⟨w, hw⟩ := hY
        have hwx : w = x := by
          have : w ∈ insert x A := hU ▸ Or.inr hw
          rcases this with h | h
          · exact h
          · exact absurd ⟨w, hw, h⟩ hY0
        subst hwx
        have ha₁X : a₁ ∈ X := by
          have : a₁ ∈ X ∪ Y := hU ▸ Set.mem_insert_of_mem _ ha₁
          rcases this with h | h
          · exact h
          · exact absurd ⟨a₁, h, ha₁⟩ hY0
        exact ⟨_, _, hstep, ⟨a₁, ha₁X, rfl⟩, ⟨w, hw, rfl⟩⟩
    · obtain ⟨w, hw⟩ := hX
      have hwx : w = x := by
        have : w ∈ insert x A := hU ▸ Or.inl hw
        rcases this with h | h
        · exact h
        · exact absurd ⟨w, hw, h⟩ hX0
      subst hwx
      have ha₁Y : a₁ ∈ Y := by
        have : a₁ ∈ X ∪ Y := hU ▸ Set.mem_insert_of_mem _ ha₁
        rcases this with h | h
        · exact absurd ⟨a₁, h, ha₁⟩ hX0
        · exact h
      exact ⟨_, _, step_symm hstep, ⟨w, hw, rfl⟩, ⟨a₁, ha₁Y, rfl⟩⟩
  · intro X Y hX hY hXY hU
    by_cases hX0 : (X ∩ B).Nonempty
    · by_cases hY0 : (Y ∩ B).Nonempty
      · obtain ⟨r₁, r₂, hs, ⟨u, hu, hu1⟩, ⟨w, hw, hw2⟩⟩ := hsc.2.2.2 (X ∩ B) (Y ∩ B) hX0 hY0
          (Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left hXY)
          (by rw [← Set.union_inter_distrib_right, hU]; ext z; simp; tauto)
        exact ⟨r₁, r₂, step_mono hA' hB' hs, ⟨u, hu.1, hu1⟩, ⟨w, hw.1, hw2⟩⟩
      · obtain ⟨w, hw⟩ := hY
        have hwy : w = y := by
          have : w ∈ insert y B := hU ▸ Or.inr hw
          rcases this with h | h
          · exact h
          · exact absurd ⟨w, hw, h⟩ hY0
        subst hwy
        have hb₂X : b₂ ∈ X := by
          have : b₂ ∈ X ∪ Y := hU ▸ Set.mem_insert_of_mem _ hb₂
          rcases this with h | h
          · exact h
          · exact absurd ⟨b₂, h, hb₂⟩ hY0
        exact ⟨_, _, step_symm hstep, ⟨b₂, hb₂X, rfl⟩, ⟨w, hw, rfl⟩⟩
    · obtain ⟨w, hw⟩ := hX
      have hwy : w = y := by
        have : w ∈ insert y B := hU ▸ Or.inl hw
        rcases this with h | h
        · exact h
        · exact absurd ⟨w, hw, h⟩ hX0
      subst hwy
      have hb₂Y : b₂ ∈ Y := by
        have : b₂ ∈ X ∪ Y := hU ▸ Set.mem_insert_of_mem _ hb₂
        rcases this with h | h
        · exact absurd ⟨b₂, h, hb₂⟩ hX0
        · exact h
      exact ⟨_, _, hstep, ⟨w, hw, rfl⟩, ⟨b₂, hb₂Y, rfl⟩⟩
  · 
    obtain ⟨hip, hrS, a, b, ha, hb, hla, hrb, hint⟩ := hban
    have ea : a = a₀ := Option.some_inj.mp (ha.symm.trans ha₀)
    have eb : b = b₀ := Option.some_inj.mp (hb.symm.trans hb₀)
    subst ea eb
    have newS : ∀ v, v ∉ A ∪ B ∪ C → v ≠ x → v ≠ y → v ∉ insert x A ∪ insert y B ∪ C := by
      intro v hv h1 h2 h
      rcases h with (h | h) | h
      · rcases h with h | h
        · exact h1 h
        · exact hv (Or.inl (Or.inl h))
      · rcases h with h | h
        · exact h2 h
        · exact hv (Or.inl (Or.inr h))
      · exact hv (Or.inr h)
    have hvx : ∀ v ∈ r, v ≠ x := fun v hv e => hxr (e ▸ hv)
    have hvy : ∀ v ∈ r, v ≠ y := fun v hv e => hyr (e ▸ hv)
    refine ⟨hip, fun v hv => newS v (hrS v hv) (hvx v hv) (hvy v hv), a, b, ha, hb, ?_, ?_, ?_⟩
    · refine ⟨newS a (hrS a (mem_of_head ha)) (hvx a (mem_of_head ha)) (hvy a (mem_of_head ha)),
        ?_, ?_⟩
      · intro z hz
        rcases hz with rfl | hz
        · exact hxa₀.symm
        · exact hla.2.1 z hz
      · intro z hz
        rcases hz with (rfl | hz) | hz
        · exact fun h => hya₀ h.symm
        · exact hla.2.2 z (Or.inl hz)
        · exact hla.2.2 z (Or.inr hz)
    · refine ⟨newS b (hrS b (mem_of_last hb)) (hvx b (mem_of_last hb)) (hvy b (mem_of_last hb)),
        ?_, ?_⟩
      · intro z hz
        rcases hz with rfl | hz
        · exact hyb₀.symm
        · exact hrb.2.1 z hz
      · intro z hz
        rcases hz with (rfl | hz) | hz
        · exact fun h => hxb₀ h.symm
        · exact hrb.2.2 z (Or.inl hz)
        · exact hrb.2.2 z (Or.inr hz)
    · intro v hv h1 h2 s hs
      rcases hs with (hs | hs) | hs
      · rcases hs with rfl | hs
        · exact (hintxy v hv h1 h2).1
        · exact hint v hv h1 h2 s (Or.inl (Or.inl hs))
      · rcases hs with rfl | hs
        · exact (hintxy v hv h1 h2).2
        · exact hint v hv h1 h2 s (Or.inl (Or.inr hs))
      · exact hint v hv h1 h2 s (Or.inr hs)
end ext
end SPGT.S13B
open SPGT.S13B StrongPerfectGraph.OddPrism in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G)
    (hbsp : ¬ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G)
    (A C B : Set V) (r : List V)
    (hK : StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase G A C B r)
    (hc1 : ∀ F : Set V,
      (∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B f ∧
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B f ∧ ¬ ∀ x ∈ A ∪ B, G.Adj f x) →
      StrongPerfectGraph.Main.IsConnectedSet G F →
      (∀ f ∈ F, ∀ w, G.Adj f w → w ∉ A ∪ B ∪ C → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w →
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w → ¬ (∀ x ∈ A ∪ B, G.Adj w x) → w ∈ F) →
      (∀ f ∈ F, ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj f s) ∨
      ((∀ f ∈ F, ∀ w, G.Adj f w → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B w ∧
          ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B w) ∧
        (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∧ (∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s)))
    (hN : ∃ v, v ∉ A ∪ B ∪ C ∧ ∀ x ∈ A ∪ B, G.Adj v x) :
    C = ∅ ∧
      ∀ v, v ∉ A ∪ B ∪ C → ¬ StrongPerfectGraph.OddPrism.IsLeftStar G A C B v →
        ¬ StrongPerfectGraph.OddPrism.IsRightStar G A C B v → ¬ (∀ x ∈ A ∪ B, G.Adj v x) →
        ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj v s := by
  classical
  by_contra hcon
  obtain ⟨n, hnS, hnc⟩ := hN
  have hst := hK.1.1
  have hsc := hst.1
  obtain ⟨a₀, b₀, ha₀, hb₀, hla, hrb, hrS, hint⟩ := banister_data hst.2.1
  have hlen := hst.2.2
  have hip := hst.2.1.1
  have hAB := sc_AB hsc
  obtain ⟨a₁, ha₁⟩ := sc_Ane hsc
  obtain ⟨bb, hbb⟩ := sc_Bne hsc
  have hpos : 0 < r.length := by omega
  have e0 := head_eq_getElem ha₀ hpos
  have e1 := last_eq_getElem hb₀ hpos
  have hnd := ip_nodup hip
  set Hs : Set V := {v | v ∉ A ∪ B ∪ C ∧ ¬ IsLeftStar G A C B v ∧ ¬ IsRightStar G A C B v ∧
    ¬ ∀ x ∈ A ∪ B, G.Adj v x} with hHs
  set att : V → Prop := fun v => ∃ w ∈ compOf G Hs v, ∃ s ∈ A ∪ B ∪ C, G.Adj w s with hatt
  have c1 : ∀ v ∈ Hs, att v → ∀ f ∈ compOf G Hs v, ∀ w, G.Adj f w →
      ¬ IsLeftStar G A C B w ∧ ¬ IsRightStar G A C B w := by
    intro v hv hav
    rcases hc1 (compOf G Hs v) (fun f hf => hf.1) (compOf_conn G Hs v)
        (fun f hf w hfw h1 h2 h3 h4 => compOf_adj hf ⟨h1, h2, h3, h4⟩ hfw) with h | h
    · obtain ⟨w, hw, s, hs, hws⟩ := hav
      exact absurd hws (h w hw s hs)
    · exact h.1
  have att_RW : ∀ u v, RW G Hs u v → att v → att u := by
    rintro u v huv ⟨w, hw, s, hs, hws⟩
    exact ⟨w, ⟨hw.1, huv.trans' hw.2⟩, s, hs, hws⟩
  have att_self : ∀ v, v ∈ Hs → ∀ s ∈ A ∪ B ∪ C, G.Adj v s → att v :=
    fun v hv s hs hvs => ⟨v, self_mem_compOf hv, s, hs, hvs⟩
  set Nset : Set V := {v | v ∉ A ∪ B ∪ C ∧ ∀ x ∈ A ∪ B, G.Adj v x} with hNset
  set Bs : Set V := {v | v ∈ Nset ∨ v ∈ A ∨ v ∈ B} with hBs
  set As : Set V := Bsᶜ with hAs
  set Y : Set V := {v | v ∈ C ∨ (v ∈ Hs ∧ att v)} with hY
  have mkAs : ∀ v, v ∉ Nset → v ∉ A → v ∉ B → v ∈ As := by
    intro v h1 h2 h3 h; rcases h with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have rAs : ∀ v ∈ r, v ∈ As := by
    intro v hv
    have hvS := hrS v hv
    refine mkAs v (fun h => ?_) (fun h => hvS (Or.inl (Or.inl h))) (fun h => hvS (Or.inl (Or.inr h)))
    by_cases h0 : v = a₀
    · subst h0; exact hla.2.2 bb (Or.inl hbb) (h.2 bb (Or.inr hbb))
    by_cases h1 : v = b₀
    · subst h1; exact hrb.2.2 a₁ (Or.inl ha₁) (h.2 a₁ (Or.inl ha₁))
    exact hint v hv h0 h1 a₁ (Or.inl (Or.inl ha₁)) (h.2 a₁ (Or.inl ha₁))
  have hYcl : ∀ u ∈ Y, ∀ w ∈ As, G.Adj u w → w ∈ Y := by
    intro u hu w hw huw
    have hwN : w ∉ Nset := fun h => hw (Or.inl h)
    have hwA : w ∉ A := fun h => hw (Or.inr (Or.inl h))
    have hwB : w ∉ B := fun h => hw (Or.inr (Or.inr h))
    by_cases hwS : w ∈ A ∪ B ∪ C
    · left
      rcases hwS with (h | h) | h
      · exact absurd h hwA
      · exact absurd h hwB
      · exact h
    have hwn : ¬ ∀ x ∈ A ∪ B, G.Adj w x := fun h => hwN ⟨hwS, h⟩
    rcases hu with hu | ⟨huH, hua⟩
    · by_cases hl : IsLeftStar G A C B w
      · exact absurd huw.symm (hl.2.2 u (Or.inr hu))
      by_cases hr : IsRightStar G A C B w
      · exact absurd huw.symm (hr.2.2 u (Or.inr hu))
      have hwH : w ∈ Hs := ⟨hwS, hl, hr, hwn⟩
      exact Or.inr ⟨hwH, att_self w hwH u (Or.inr hu) huw.symm⟩
    · have := c1 u huH hua u (self_mem_compOf huH) w huw
      have hwH : w ∈ Hs := ⟨hwS, this.1, this.2, hwn⟩
      exact Or.inr ⟨hwH, att_RW w u (RW.single' huw.symm hwH huH) hua⟩
  have hu0 : ∃ u ∈ Y, u ∈ As := by
    by_cases hC : C = ∅
    · have h' : ¬ ∀ v, v ∉ A ∪ B ∪ C → ¬ IsLeftStar G A C B v → ¬ IsRightStar G A C B v →
          ¬ (∀ x ∈ A ∪ B, G.Adj v x) → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj v s := fun h => hcon ⟨hC, h⟩
      push Not at h'
      obtain ⟨v, hvS, hl, hr, hn, s, hs, hvs⟩ := h'
      have hvH : v ∈ Hs := ⟨hvS, hl, hr, by push Not; exact hn⟩
      refine ⟨v, Or.inr ⟨hvH, att_self v hvH s hs hvs⟩, mkAs v (fun h => hvH.2.2.2 h.2)
        (fun h => hvS (Or.inl (Or.inl h))) (fun h => hvS (Or.inl (Or.inr h)))⟩
    · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hC
      exact ⟨c, Or.inl hc, mkAs c (fun h => h.1 (Or.inr hc)) (fun h => disj_mem (sc_AC hsc) h hc)
        (fun h => disj_mem (sc_BC hsc) h hc)⟩
  obtain ⟨u₀, hu₀Y, hu₀A⟩ := hu0
  have hskew : StrongPerfectGraph.Main.IsSkewPartition G As Bs := by
    refine ⟨Set.disjoint_left.mpr fun v h1 h2 => h1 h2, by ext v; simp [hAs], ?_, ?_⟩
    · intro hconn
      have h := (conn_iff_RW.mp hconn) u₀ hu₀A a₀ (rAs a₀ (mem_of_head ha₀))
      have := RW.closed' hYcl h hu₀Y
      rcases this with h | h
      · exact hla.1 (Or.inr h)
      · exact h.1.2.1 hla
    · intro hconn
      have hnB : n ∈ Bs := Or.inl ⟨hnS, hnc⟩
      have h := (conn_iff_RW.mp hconn) n hnB a₁ (Or.inr (Or.inl ha₁))
      have hcl : ∀ x ∈ Nset, ∀ z ∈ Bs, Gᶜ.Adj x z → z ∈ Nset := by
        intro x hx z hz hxz
        rw [SimpleGraph.compl_adj] at hxz
        rcases hz with hz | hz | hz
        · exact hz
        · exact absurd (hx.2 z (Or.inl hz)) hxz.2
        · exact absurd (hx.2 z (Or.inr hz)) hxz.2
      exact (RW.closed' hcl h ⟨hnS, hnc⟩).1 (Or.inl (Or.inl ha₁))
  have hnl : ¬ SPGT.IsLoose G As Bs := fun hl => hbsp (SPGT.Tools.lemma_4_2 G hG As Bs hskew hl)
  have hnB : n ∈ Bs := Or.inl ⟨hnS, hnc⟩
  set N' := compOf Gᶜ Bs n with hN'
  have hN'comp := compOf_isComponent (G := Gᶜ) hnB
  have hN'N : ∀ z ∈ N', z ∈ Nset := by
    intro z hz
    have hcl : ∀ x ∈ Nset, ∀ z ∈ Bs, Gᶜ.Adj x z → z ∈ Nset := by
      intro x hx z hz hxz
      rw [SimpleGraph.compl_adj] at hxz
      rcases hz with hz | hz | hz
      · exact hz
      · exact absurd (hx.2 z (Or.inl hz)) hxz.2
      · exact absurd (hx.2 z (Or.inr hz)) hxz.2
    exact RW.closed' hcl hz.2 ⟨hnS, hnc⟩
  have hnc' : ∀ a ∈ As, ¬ StrongPerfectGraph.Main.IsCompleteTo G a N' :=
    fun a ha hc => hnl (Or.inr ⟨a, ha, N', hN'comp, hc⟩)
  obtain ⟨b₂, hb₂, hab⟩ := A_nonnbr hsc a₁ ha₁
  have hodd := (banister_rung_odd G hG hprism A C B hsc r hst.2.1).2
  set P : List V := a₁ :: (r ++ [b₂]) with hP
  have hPlen : P.length = r.length + 2 := by simp [hP]
  have hPi : ∀ k (hk : k < r.length), P[k+1]? = some r[k] := by
    intro k hk
    simp only [hP, List.getElem?_cons_succ]
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hP0 : P[0]? = some a₁ := by simp [hP]
  have hPmem : ∀ i v, P[i]? = some v → i = 0 ∨ i = r.length + 1 ∨ (1 ≤ i ∧ i ≤ r.length ∧ v ∈ r) := by
    intro i v hv
    rcases i with _ | k
    · exact Or.inl rfl
    · by_cases hk : k < r.length
      · right; right
        rw [hPi k hk] at hv
        exact ⟨by omega, by omega, Option.some_inj.mp hv ▸ List.getElem_mem _⟩
      · right; left
        have := (List.getElem?_eq_some_iff.mp hv).1
        omega
  have hb₂r : b₂ ∉ r := fun h => hrS b₂ h (Or.inl (Or.inr hb₂))
  have ha₁r : a₁ ∉ r := fun h => hrS a₁ h (Or.inl (Or.inl ha₁))
  have hIP : IsInducedPath G P := by
    refine ip_cons (ip_append_single hip hb₂r ?_) ?_ ?_
    · intro x hx
      constructor
      · intro hxb
        by_cases h1 : x = b₀
        · subst h1; exact hb₀
        by_cases h0 : x = a₀
        · subst h0; exact absurd hxb (hla.2.2 b₂ (Or.inl hb₂))
        exact absurd hxb (hint x hx h0 h1 b₂ (Or.inl (Or.inr hb₂)))
      · intro h
        have : x = b₀ := Option.some_inj.mp (h.symm.trans hb₀)
        subst this; exact hrb.2.1 b₂ hb₂
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact ha₁r h
      · simp only [List.mem_singleton] at h
        exact disj_mem hAB ha₁ (h ▸ hb₂)
    · intro x hx
      have hhead : (r ++ [b₂]).head? = some a₀ := by
        rw [List.head?_append, ha₀]; rfl
      rw [hhead]
      constructor
      · intro hax
        rcases List.mem_append.mp hx with hx | hx
        · by_cases h0 : x = a₀
          · rw [h0]
          by_cases h1 : x = b₀
          · subst h1; exact absurd hax.symm (hrb.2.2 a₁ (Or.inl ha₁))
          exact absurd hax.symm (hint x hx h0 h1 a₁ (Or.inl (Or.inl ha₁)))
        · simp only [List.mem_singleton] at hx
          subst hx; exact absurd hax hab
      · intro h
        have : x = a₀ := Option.some_inj.mp (h.symm)
        subst this; exact (hla.2.1 a₁ ha₁).symm
  have hlast : P.getLast? = some b₂ := by
    rw [hP, ← List.cons_append, List.getLast?_append]; simp
  have hPX : ∀ v ∈ P, v ∉ N' := by
    intro v hv hvN
    have hvN' := hN'N v hvN
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hvN'.1 (Or.inl (Or.inl ha₁))
    rcases List.mem_append.mp hv with hv | hv
    · exact rAs v hv (Or.inl hvN')
    · simp only [List.mem_singleton] at hv
      subst hv; exact hvN'.1 (Or.inl (Or.inr hb₂))
  have hoddP : Odd (P.length - 1) := by
    rw [hPlen]; obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have hcomp : ∀ z ∈ A ∪ B, StrongPerfectGraph.Main.IsCompleteTo G z N' :=
    fun z hz x hx => ((hN'N x hx).2 z hz).symm
  rcases SPGT.Tools.lemma_2_1 G hG N' (compOf_conn Gᶜ Bs n) P (ip_to_main hIP) hPX hoddP a₁ b₂
      hP0 hlast (hcomp a₁ (Or.inl ha₁)) (hcomp b₂ (Or.inr hb₂)) with hE | ⟨_, x, hx, y, hy, hL⟩ | ⟨h4, _⟩
  · obtain ⟨i, u, w, hu, hw, hcu, hcw⟩ := hE
    rcases hPmem i u hu with h0 | hl | ⟨_, _, hur⟩
    · subst h0
      rcases hPmem 1 w hw with h | h | ⟨_, _, hwr⟩
      · omega
      · omega
      · exact hnc' w (rAs w hwr) hcw
    · have := (List.getElem?_eq_some_iff.mp hw).1
      omega
    · exact hnc' u (rAs u hur) hcu
  · 
    obtain ⟨hnxy, hxi, hyi⟩ := hL
    have hxN := hN'N x hx
    have hyN := hN'N y hy
    have hP1 : P[1]? = some a₀ := by rw [hPi 0 hpos, e0]
    have hPl : P[r.length - 1 + 1]? = some b₀ := by rw [hPi (r.length - 1) (by omega), e1]
    have hxa₀ : G.Adj x a₀ := (hxi 1 a₀ hP1).mpr (Or.inr (Or.inl rfl))
    have hya₀ : ¬ G.Adj y a₀ := fun h => by
      have := (hyi 1 a₀ hP1).mp h; omega
    have hxb₀ : ¬ G.Adj x b₀ := fun h => by
      have := (hxi _ b₀ hPl).mp h; omega
    have hyb₀ : G.Adj y b₀ := (hyi _ b₀ hPl).mpr (Or.inr (Or.inl (by omega)))
    have hxy : x ≠ y := by
      rintro rfl; exact hya₀ hxa₀
    have hxr : x ∉ r := fun h => rAs x h (Or.inl hxN)
    have hyr : y ∉ r := fun h => rAs y h (Or.inl hyN)
    have hintxy : ∀ v ∈ r, v ≠ a₀ → v ≠ b₀ → ¬ G.Adj v x ∧ ¬ G.Adj v y := by
      intro v hv h0 h1
      obtain ⟨k, hk, rfl⟩ := exists_index hv
      have hk0 : k ≠ 0 := by rintro rfl; exact h0 e0
      have hk1 : k ≠ r.length - 1 := by rintro rfl; exact h1 e1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (hxi (k+1) _ (hPi k hk)).mp h.symm; omega
      · have := (hyi (k+1) _ (hPi k hk)).mp h.symm; omega
    have hnew := ext_staircase hst ha₀ hb₀ hxN.1 hyN.1 hxy hnxy hxN.2 hyN.2 ha₁ hb₂ hab
      hxa₀ hxb₀ hyb₀ hya₀ hxr hyr hintxy
    apply hK.1.2
    refine ⟨insert x A, C, insert y B, r, hnew, Set.subset_insert _ _, Set.subset_insert _ _,
      le_rfl, ?_⟩
    refine ⟨?_, fun h => hxN.1 (h (Or.inl (Or.inl (Set.mem_insert _ _))))⟩
    intro v hv
    rcases hv with (h | h) | h
    · exact Or.inl (Or.inl (Set.mem_insert_of_mem _ h))
    · exact Or.inl (Or.inr (Set.mem_insert_of_mem _ h))
    · exact Or.inr h
  · omega
