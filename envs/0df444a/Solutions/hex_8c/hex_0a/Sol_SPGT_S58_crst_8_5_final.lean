-- Prove2me | solution 1 for SPGT.S58.crst_8_5_final
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:55:17.333081+00:00
-- url     : https://prove2.me/submissions/ec8dd22f-c0c9-4a26-8db9-3ce0453201e6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_dd.hex_ab.Thm_SPGT_S58_crst_5_8
import Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem deg3 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J) (w : W) :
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

theorem nbr_ne {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a : W) : ∃ v, J.Adj w v ∧ v ≠ a := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
  by_cases h : v₁ = a
  · exact ⟨v₂, h2, fun e => h12 (h.trans e.symm)⟩
  · exact ⟨v₁, h1, h⟩

theorem nbr_ne2 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a b : W) : ∃ v, J.Adj w v ∧ v ≠ a ∧ v ≠ b := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
  by_cases ha1 : v₁ = a
  · by_cases hb2 : v₂ = b
    · exact ⟨v₃, h3, fun e => h13 (ha1.trans e.symm), fun e => h23 (hb2.trans e.symm)⟩
    · exact ⟨v₂, h2, fun e => h12 (ha1.trans e.symm), hb2⟩
  · by_cases hb1 : v₁ = b
    · by_cases ha2 : v₂ = a
      · exact ⟨v₃, h3, fun e => h23 (ha2.trans e.symm), fun e => h13 (hb1.trans e.symm)⟩
      · exact ⟨v₂, h2, ha2, fun e => h12 (hb1.trans e.symm)⟩
    · exact ⟨v₁, h1, ha1, hb1⟩

theorem two_nbrs_ne {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a : W) : ∃ v₁ v₂, J.Adj w v₁ ∧ J.Adj w v₂ ∧ v₁ ≠ v₂ ∧ v₁ ≠ a ∧ v₂ ≠ a := by
  obtain ⟨v₁, h1, h1a⟩ := nbr_ne J hJ w a
  obtain ⟨v₂, h2, h2a, h21⟩ := nbr_ne2 J hJ w a v₁
  exact ⟨v₁, v₂, h1, h2, fun e => h21 e.symm, h1a, h2a⟩

section strip
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}

theorem ss_same_edge (hS : IsStripSystem J G S N) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    {z : V} (h1 : z ∈ S a b) (h2 : z ∈ S c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact Set.disjoint_left.mp (hS.2.1 a b c d hab hcd h) h1 h2

theorem ss_N_end (hS : IsStripSystem J G S N) {t a b : W} (hab : J.Adj a b) {z : V}
    (hz : z ∈ N t) (hzS : z ∈ S a b) : t = a ∨ t = b := by
  obtain ⟨c, htc, hc⟩ := hS.2.2.1 t z hz
  have := ss_same_edge hS htc hab hc hzS
  rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem rung_reverse' {u v : W} (hsym : S u v = S v u) {Q : List V}
    (hQ : IsRung G S N u v Q) : IsRung G S N v u Q.reverse := by
  obtain ⟨hP, hSm, hNu, hNv⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa using hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
    intro i j
    have hi := i.2; have hj := j.2
    simp only [List.length_reverse] at hi hj
    simp only [List.get_eq_getElem, List.getElem_reverse]
    have := hP.2.2 ⟨Q.length - 1 - i.1, by omega⟩ ⟨Q.length - 1 - j.1, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
  · intro z hz; rw [← hsym]; exact hSm z (List.mem_reverse.mp hz)
  · intro z hz; rw [List.head?_reverse]; exact hNv z (List.mem_reverse.mp hz)
  · intro z hz; rw [List.getLast?_reverse]; exact hNu z (List.mem_reverse.mp hz)

theorem rung_reverse (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v) {Q : List V}
    (hQ : IsRung G S N u v Q) : IsRung G S N v u Q.reverse :=
  rung_reverse' (hS.1 u v huv) hQ

theorem choice_exists [Fintype W] (hS : IsStripSystem J G S N) (Q : W → W → List V)
    (hQ : ∀ u v, J.Adj u v → IsRung G S N u v (Q u v)) :
    ∃ R, IsChoiceOfRungs J G S N R ∧ ∀ u v, J.Adj u v → R u v = Q u v ∨ R u v = (Q v u).reverse := by
  classical
  let e := Fintype.equivFin W
  let R : W → W → List V := fun u v => if (e u).1 ≤ (e v).1 then Q u v else (Q v u).reverse
  refine ⟨R, fun u v huv => ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · simp only [R]
    split_ifs
    · exact hQ u v huv
    · exact rung_reverse hS huv.symm (hQ v u huv.symm)
  · simp only [R]
    have hne : (e u).1 ≠ (e v).1 := by
      intro h; exact huv.ne (e.injective (Fin.ext h))
    split_ifs with h1 h2 h2
    · omega
    · simp
    · rfl
    · omega
  · simp only [R]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem choice_app_sub {R : W → W → List V} (hR : ∀ u v, J.Adj u v → IsRung G S N u v (R u v)) :
    appVerts J R ⊆ ssVerts J S := by
  rintro y ⟨u, v, huv, hy⟩
  exact ⟨u, v, huv, (hR u v huv).2.1 y hy⟩

end strip

theorem app_same_edge {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d) {z : V}
    (h1 : z ∈ R a b) (h2 : z ∈ R c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact hR.2.1 a b c d hab hcd h z h1 h2

theorem head_mem {V : Type*} {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_head? h

theorem last_mem {V : Type*} {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h

theorem sym2_mem_left {W : Type*} {a b c d : W} (h : s(a, b) = s(c, d)) : c = a ∨ c = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

theorem conn_of_path {V : Type*} (G : SimpleGraph V) (l : List V) (hl : IsInducedPath G l) :
    IsConnectedSet G {z | z ∈ l} := by
  have hadj : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i+1] := by
    intro i h
    have := (hl.2.2 ⟨i, by omega⟩ ⟨i+1, h⟩).2 (Or.inl rfl)
    simpa using this
  have reach : ∀ k (hk : k < l.length),
      (G.induce {z | z ∈ l}).Reachable ⟨l[0], List.getElem_mem (by omega)⟩ ⟨l[k], List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj l[k] l[k+1]
      exact hadj k hk
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact (reach i hi).symm.trans (reach j hj)

end S58l

namespace S58l

theorem sym2_has {W : Type*} {c d b e : W} (h : s(c, d) = s(b, e)) : c = b ∨ d = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem head_exists {V : Type*} {l : List V} (h : l ≠ []) : ∃ x, l.head? = some x := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, rfl⟩

theorem appN_not_on {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {r₁ x : V}
    (hr : (R b₁ b₂).head? = some r₁) (hx : x ∈ appN J R b₁) (hxr : x ≠ r₁) : x ∉ R b₁ b₂ := by
  intro hxR
  obtain ⟨u, hb1u, hh⟩ := hx
  have e := app_same_edge hR hb1u hb (head_mem hh) hxR
  rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
  · subst h; rw [hr] at hh; exact hxr (Option.some.inj hh).symm
  · exact hb.ne h

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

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

theorem ip_append {G : SimpleGraph V} : ∀ (B : List V) (A : List V), IsInducedPath G A → IsInducedPath G B →
    (∀ x ∈ A, x ∉ B) → (∀ x ∈ A, ∀ y ∈ B, G.Adj x y ↔ A.getLast? = some x ∧ B.head? = some y) →
    IsInducedPath G (A ++ B)
  | [], _, _, hB, _, _ => absurd rfl hB.1
  | [b], A, hA, _, hd, hc => by
    refine ip_append_single hA (fun hb => hd b hb (by simp)) ?_
    intro x hx
    rw [hc x hx b (by simp)]
    simp
  | b :: c :: B', A, hA, hB, hd, hc => by
    have hA' : IsInducedPath G (A ++ [b]) := by
      refine ip_append_single hA (fun hb => hd b hb (by simp)) ?_
      intro x hx
      rw [hc x hx b (by simp)]
      simp
    have hB' : IsInducedPath G (c :: B') := by
      have := ip_drop hB (k := 1) (by simp)
      simpa using this
    have hnd := hB.2.1
    have key := ip_append (c :: B') (A ++ [b]) hA' hB' ?_ ?_
    · simpa using key
    · intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx (List.mem_cons_of_mem _ hx')
      · simp at hx; subst hx
        exact (List.nodup_cons.mp hnd).1 hx'
    · intro x hx y hy
      rw [List.getLast?_append, List.getLast?_singleton]
      simp only [Option.some_or, List.head?_cons, Option.some.injEq]
      rcases List.mem_append.mp hx with hx | hx
      · have hxb : x ≠ b := fun e => hd x hx (e ▸ List.mem_cons_self)
        rw [hc x hx y (List.mem_cons_of_mem _ hy)]
        simp only [List.head?_cons, Option.some.injEq]
        constructor
        · rintro ⟨-, rfl⟩
          exact absurd hy (List.nodup_cons.mp hnd).1
        · rintro ⟨h, -⟩; exact absurd h.symm hxb
      · simp at hx; subst hx
        obtain ⟨k, hk, rfl⟩ := exists_index hy
        have := ip_adj_iff hB (i := 0) (j := k + 1) (by simp) (by simp at hk ⊢; omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
        rw [this]
        constructor
        · intro h
          refine ⟨rfl, ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; simp
        · rintro ⟨-, h⟩
          rcases k with _ | k
          · simp
          · exfalso
            simp only [List.getElem_cons_succ] at h
            have hnd' := (List.nodup_cons.mp hnd).2
            have := idx_inj hnd' (i := 0) (j := k + 1) (by simp) (by simp at hk ⊢; omega)
              (by simpa using h)
            omega

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

section
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}

theorem choice_update [DecidableEq W] (hS : IsStripSystem J G S N) {R : W → W → List V}
    (hR : IsChoiceOfRungs J G S N R) {a b : W} (hab : J.Adj a b) {Q : List V}
    (hQ : IsRung G S N a b Q) :
    ∃ R', IsChoiceOfRungs J G S N R' ∧ R' a b = Q ∧ ∀ c d, s(c, d) ≠ s(a, b) → R' c d = R c d := by
  let R' : W → W → List V := fun c d =>
    if c = a ∧ d = b then Q else if c = b ∧ d = a then Q.reverse else R c d
  have hne : a ≠ b := hab.ne
  have hR'1 : ∀ c d, s(c, d) ≠ s(a, b) → R' c d = R c d := by
    intro c d hcd
    have h1 : ¬ (c = a ∧ d = b) := by rintro ⟨rfl, rfl⟩; exact hcd rfl
    have h2 : ¬ (c = b ∧ d = a) := by rintro ⟨rfl, rfl⟩; exact hcd Sym2.eq_swap
    simp only [R', h1, h2, if_false]
  have hab' : R' a b = Q := by simp [R']
  have hba' : R' b a = Q.reverse := by simp [R', hne.symm]
  refine ⟨R', fun c d hcd => ?_, hab', hR'1⟩
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [hab', hba']; exact ⟨hQ, rfl⟩
  · by_cases h2 : c = b ∧ d = a
    · obtain ⟨rfl, rfl⟩ := h2
      rw [hab', hba']; exact ⟨rung_reverse hS hab hQ, by simp⟩
    · have e : s(c, d) ≠ s(a, b) := by
        intro e
        rcases Sym2.eq_iff.mp e with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h1 ⟨h, h'⟩
        · exact h2 ⟨h, h'⟩
      have e' : s(d, c) ≠ s(a, b) := by rw [Sym2.eq_swap]; exact e
      rw [hR'1 c d e, hR'1 d c e']
      exact hR c d hcd

theorem extend_strip [Fintype W] (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v)
    (F : Set V) (p₁ : V) (hp₁ : p₁ ∈ F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hrung : ∀ f ∈ F, ∃ Q, IsRung G (fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)})
      (fun a => N a ∪ {y | y = p₁ ∧ a = v}) u v Q ∧ f ∈ Q)
    (hdisj : ∀ w x, J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x → ∀ f ∈ F, ∀ z ∈ S w x, ¬ G.Adj f z)
    (hu : ∀ w, J.Adj u w → w ≠ v → ∀ f ∈ F, ∀ z ∈ S u w, ¬ G.Adj f z)
    (hv : ∀ w, J.Adj v w → w ≠ u → ∀ f ∈ F, ∀ z ∈ S v w, (G.Adj f z ↔ f = p₁ ∧ z ∈ N v)) :
    ¬ IsMaximalSS J G S N := by
  intro hmax
  set S' : W → W → Set V := fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)} with hS'
  set N' : W → Set V := fun a => N a ∪ {y | y = p₁ ∧ a = v} with hN'
  have hNsub : ∀ a, ∀ z ∈ N a, z ∈ ssVerts J S := by
    intro a z hz
    obtain ⟨c, hac, hc⟩ := hS.2.2.1 a z hz
    exact ⟨a, c, hac, hc⟩
  have hSsub : ∀ a b, J.Adj a b → ∀ z ∈ S a b, z ∈ ssVerts J S := fun a b h z hz => ⟨a, b, h, hz⟩
  have hFN : ∀ f ∈ F, ∀ a, f ∉ N a := fun f hf a h => hFd f hf (hNsub a f h)
  have hFS : ∀ f ∈ F, ∀ a b, J.Adj a b → f ∉ S a b := fun f hf a b h hm => hFd f hf (hSsub a b h f hm)

  have old_rung : ∀ a b, J.Adj a b → ∀ Q, IsRung G S N a b Q → IsRung G S' N' a b Q := by
    intro a b hab Q hQ
    obtain ⟨hP, hSm, hNa, hNb⟩ := hQ
    have hp1Q : p₁ ∉ Q := fun h => hFS p₁ hp₁ a b hab (hSm p₁ h)
    refine ⟨hP, fun z hz => Or.inl (hSm z hz), fun z hz => ?_, fun z hz => ?_⟩
    · rw [← hNa z hz]
      constructor
      · rintro (h | ⟨rfl, -⟩)
        · exact h
        · exact absurd hz hp1Q
      · exact fun h => Or.inl h
    · rw [← hNb z hz]
      constructor
      · rintro (h | ⟨rfl, -⟩)
        · exact h
        · exact absurd hz hp1Q
      · exact fun h => Or.inl h
  have hsym' : ∀ a b, J.Adj a b → S' a b = S' b a := by
    intro a b hab
    simp only [hS', hS.1 a b hab, Sym2.eq_swap (a := a) (b := b)]
  have hS'strip : IsStripSystem J G S' N' := by
    refine ⟨hsym', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d hab hcd hne
      rw [Set.disjoint_left]
      rintro z (hz | ⟨hzF, hz1⟩) (hz' | ⟨hzF', hz2⟩)
      · exact Set.disjoint_left.mp (hS.2.1 a b c d hab hcd hne) hz hz'
      · exact hFS z hzF' a b hab hz
      · exact hFS z hzF c d hcd hz'
      · exact hne (hz1.trans hz2.symm)
    · rintro a z (hz | ⟨rfl, rfl⟩)
      · obtain ⟨c, hac, hc⟩ := hS.2.2.1 a z hz
        exact ⟨c, hac, Or.inl hc⟩
      · exact ⟨u, huv.symm, Or.inr ⟨hp₁, Sym2.eq_swap⟩⟩
    · rintro a b hab z (hz | ⟨hzF, he⟩)
      · obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 a b hab z hz
        exact ⟨Q, old_rung a b hab Q hQ, hzQ⟩
      · obtain ⟨Q, hQ, hzQ⟩ := hrung z hzF
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Q, hQ, hzQ⟩
        · exact ⟨Q.reverse, rung_reverse' (hsym' b a huv) hQ, List.mem_reverse.mpr hzQ⟩
    · intro a b c d hab hcd h1 h2 h3 h4
      rintro y (hy | ⟨hyF, hy1⟩) z (hz | ⟨hzF, hz1⟩)
      · exact hS.2.2.2.2.1 a b c d hab hcd h1 h2 h3 h4 y hy z hz
      · rcases Sym2.eq_iff.mp hz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro hadj; exact hdisj a b hab (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) z hzF y hy hadj.symm
        · intro hadj; exact hdisj a b hab (Ne.symm h2) (Ne.symm h4) (Ne.symm h1) (Ne.symm h3) z hzF y hy hadj.symm
      · rcases Sym2.eq_iff.mp hy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdisj c d hcd h1 h2 h3 h4 y hyF z hz
        · exact hdisj c d hcd h3 h4 h1 h2 y hyF z hz
      · exfalso
        rcases Sym2.eq_iff.mp (hy1.trans hz1.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h1 rfl
        · exact h2 rfl
    · intro a b c hab hac hbc
      have hyN' : ∀ y, y ∉ F → (y ∈ N' a ↔ y ∈ N a) := by
        intro y hy
        constructor
        · rintro (h | ⟨rfl, -⟩)
          · exact h
          · exact absurd hp₁ hy
        · exact fun h => Or.inl h

      have step : ∀ b c, J.Adj a b → J.Adj a c → b ≠ c → ∀ y ∈ F, s(a, b) = s(u, v) →
          ∀ z ∈ S a c, (G.Adj y z ↔ y ∈ N' a ∧ z ∈ N' a) := by
        intro b c hab hac hbc y hyF he z hz
        have hzF : z ∉ F := fun h => hFS z h a c hac hz
        rw [hyN' z hzF]
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [iff_false_intro (hu c hac (Ne.symm hbc) y hyF z hz)]
          simp only [false_iff, not_and]
          rintro (h | ⟨-, h⟩)
          · exact absurd h (hFN y hyF a)
          · exact absurd h huv.ne
        · rw [hv c hac (Ne.symm hbc) y hyF z hz]
          constructor
          · rintro ⟨rfl, h⟩; exact ⟨Or.inr ⟨rfl, rfl⟩, h⟩
          · rintro ⟨(h | ⟨rfl, -⟩), h'⟩
            · exact absurd h (hFN y hyF _)
            · exact ⟨rfl, h'⟩
      rintro y (hy | ⟨hyF, hy1⟩) z (hz | ⟨hzF, hz1⟩)
      · have hyF : y ∉ F := fun h => hFS y h a b hab hy
        have hzF : z ∉ F := fun h => hFS z h a c hac hz
        rw [hyN' y hyF, hyN' z hzF]
        exact hS.2.2.2.2.2.1 a b c hab hac hbc y hy z hz
      · rw [G.adj_comm, and_comm]
        exact step c b hac hab (Ne.symm hbc) z hzF hz1 y hy
      · exact step b c hab hac hbc y hyF hy1 z hz
      · exfalso
        rcases Sym2.eq_iff.mp (hy1.trans hz1.symm) with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact hbc h
        · exact hab.ne rfl
    · obtain ⟨Rs, hRs, hcyc⟩ := hS.2.2.2.2.2.2
      exact ⟨Rs, fun a b hab => ⟨old_rung a b hab _ (hRs a b hab).1, (hRs a b hab).2⟩, hcyc⟩
  apply hmax.2
  refine ⟨S', N', hS'strip, ?_, ?_, ?_⟩
  · rw [Set.ssubset_iff_of_subset]
    · refine ⟨p₁, ⟨u, v, huv, Or.inr ⟨hp₁, rfl⟩⟩, hFd p₁ hp₁⟩
    · rintro z ⟨a, b, hab, hz⟩; exact ⟨a, b, hab, Or.inl hz⟩
  · intro a b hab
    ext z
    constructor
    · rintro ⟨hz | ⟨hzF, -⟩, hzS⟩
      · exact hz
      · exact absurd hzS (hFd z hzF)
    · intro hz; exact ⟨Or.inl hz, a, b, hab, hz⟩
  · intro a z hz; exact Or.inl hz

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem sym2_same_left {W : Type*} {a b c : W} (h : s(a, b) = s(a, c)) (hab : a ≠ b) : b = c := by
  rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact h'
  · exact absurd h'.symm hab

theorem rung_head_N {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
    {N : W → Set V} {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) {a b : W} (hab : J.Adj a b)
    {r : V} (hr : (R a b).head? = some r) : r ∈ N a :=
  ((hRc a b hab).1.2.2.1 r (head_mem hr)).mpr hr

theorem appN_sub_N {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
    {N : W → Set V} {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) {a : W} {r : V}
    (hr : r ∈ appN J R a) : r ∈ N a := by
  obtain ⟨b, hab, hh⟩ := hr
  exact rung_head_N hRc hab hh

theorem a_full {W V : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {J : SimpleGraph W} (hJ : IsThreeConn J) {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) {F : Set V}
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) (hRapp : IsAppearance J G R)
    {P : List V} (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F) {p₁ p₂ : V}
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {r₁ : V}
    (hr1 : (R b₁ b₂).head? = some r₁)
    (hpa : ∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x)
    {y : V} (hyR : y ∈ R b₁ b₂) (hyr : y ≠ r₁) (hpy : G.Adj p₂ y) :
    {z | z ∈ P} = F := by
  have hRb := (hRc b₁ b₂ hb).1
  by_contra hne
  have hloc' := hmin {z | z ∈ P} (fun z hz => hPF z hz) hne (conn_of_path G P hP)
  obtain ⟨w1, w2, h1a, h2a, hw12, hw1, hw2⟩ := two_nbrs_ne J hJ b₁ b₂
  obtain ⟨x1, hx1⟩ := head_exists (hRc b₁ w1 h1a).1.1.1
  obtain ⟨x2, hx2⟩ := head_exists (hRc b₁ w2 h2a).1.1.1
  have hne1 : x1 ≠ r₁ := by
    intro e; subst e
    exact hw1 (sym2_same_left (app_same_edge hRapp h1a hb (head_mem hx1) (head_mem hr1)) h1a.ne)
  have hne2 : x2 ≠ r₁ := by
    intro e; subst e
    exact hw2 (sym2_same_left (app_same_edge hRapp h2a hb (head_mem hx2) (head_mem hr1)) h2a.ne)
  have hx1S : x1 ∈ S b₁ w1 := (hRc b₁ w1 h1a).1.2.1 x1 (head_mem hx1)
  have hx2S : x2 ∈ S b₁ w2 := (hRc b₁ w2 h2a).1.2.1 x2 (head_mem hx2)
  have hA1 : x1 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, w1, h1a, hx1S⟩, p₁, head_mem h₁, hpa x1 ⟨w1, h1a, hx1⟩ hne1⟩
  have hA2 : x2 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, w2, h2a, hx2S⟩, p₁, head_mem h₁, hpa x2 ⟨w2, h2a, hx2⟩ hne2⟩
  have hyS : y ∈ S b₁ b₂ := hRb.2.1 y hyR
  have hAy : y ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, b₂, hb, hyS⟩, p₂, last_mem h₂, hpy⟩
  rcases hloc' with ⟨t, ht⟩ | ⟨c, d, hcd, hcdS⟩
  · have e1 := ss_N_end hS h1a (ht hA1) hx1S
    have e2 := ss_N_end hS h2a (ht hA2) hx2S
    have htb : t = b₁ := by
      rcases e1 with h | h
      · exact h
      · rcases e2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hw12
    subst htb
    have := (hRb.2.2.1 y hyR).mp (ht hAy)
    rw [hr1] at this
    exact hyr (Option.some.inj this).symm
  · have e1 := ss_same_edge hS h1a hcd hx1S (hcdS hA1)
    have e2 := ss_same_edge hS h2a hcd hx2S (hcdS hA2)
    exact hw12 (sym2_same_left (e1.trans e2.symm) h1a.ne)

theorem vb {W V : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {J : SimpleGraph W} (hJ : IsThreeConn J) {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) {F : Set V} {v : W}
    (hv : ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v)
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) (hRapp : IsAppearance J G R)
    {b c : W} (hbc : J.Adj b c) {r : V} (hr : (R b c).head? = some r) {q : V} (hq : q ∈ F)
    (hA : ∀ y ∈ appN J R b, y ≠ r → G.Adj q y) : v = b := by
  obtain ⟨w1, w2, h1a, h2a, hw12, hw1, hw2⟩ := two_nbrs_ne J hJ b c
  obtain ⟨x1, hx1⟩ := head_exists (hRc b w1 h1a).1.1.1
  obtain ⟨x2, hx2⟩ := head_exists (hRc b w2 h2a).1.1.1
  have hne1 : x1 ≠ r := by
    intro e; subst e
    exact hw1 (sym2_same_left (app_same_edge hRapp h1a hbc (head_mem hx1) (head_mem hr)) h1a.ne)
  have hne2 : x2 ≠ r := by
    intro e; subst e
    exact hw2 (sym2_same_left (app_same_edge hRapp h2a hbc (head_mem hx2) (head_mem hr)) h2a.ne)
  have hx1S : x1 ∈ S b w1 := (hRc b w1 h1a).1.2.1 x1 (head_mem hx1)
  have hx2S : x2 ∈ S b w2 := (hRc b w2 h2a).1.2.1 x2 (head_mem hx2)
  obtain ⟨u1, hu1, hx1S'⟩ := hv x1 ⟨⟨b, w1, h1a, hx1S⟩, q, hq, hA x1 ⟨w1, h1a, hx1⟩ hne1⟩
  obtain ⟨u2, hu2, hx2S'⟩ := hv x2 ⟨⟨b, w2, h2a, hx2S⟩, q, hq, hA x2 ⟨w2, h2a, hx2⟩ hne2⟩
  have e1 := ss_same_edge hS h1a hu1 hx1S hx1S'
  have e2 := ss_same_edge hS h2a hu2 hx2S hx2S'
  by_contra hvb
  have f1 : w1 = v := by
    rcases Sym2.eq_iff.mp e1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h.symm hvb
  have f2 : w2 = v := by
    rcases Sym2.eq_iff.mp e2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h.symm hvb
  exact hw12 (f1.trans f2.symm)

theorem struct58 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    {v : W} (hv : ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v)
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) {u : W} (huv : J.Adj u v) {x : V}
    (hxX : x ∈ attachments G F (ssVerts J S)) (hxR : x ∈ R u v) (hxN : x ∉ N v)
    {w : W} (hvw : J.Adj v w) (hwu : w ≠ u) {z : V}
    (hzX : z ∈ attachments G F (ssVerts J S)) (hzR : z ∈ R v w) :
    ∃ P : List V, ∃ p₁ p₂ : V, IsInducedPath G P ∧ {y | y ∈ P} = F ∧ P.head? = some p₁ ∧
      P.getLast? = some p₂ ∧
      (∀ y ∈ appN J R v, (R v u).head? ≠ some y → G.Adj p₁ y) ∧
      (∀ q ∈ F, ∀ y ∈ appVerts J R, (R v u).head? ≠ some y → G.Adj q y →
        (q = p₁ ∧ y ∈ appN J R v) ∨ (q = p₂ ∧ y ∈ R v u)) := by
  have hRapp := (happ R hRc).1
  have hRnd := (happ R hRc).2
  have hsub := choice_app_sub (fun u v h => (hRc u v h).1)
  have hxA : x ∈ attachments G F (appVerts J R) := ⟨⟨u, v, huv, hxR⟩, hxX.2⟩
  have hzA : z ∈ attachments G F (appVerts J R) := ⟨⟨v, w, hvw, hzR⟩, hzX.2⟩
  have hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R)) := by
    rintro (⟨t, ht⟩ | ⟨a, b, hab, hsub'⟩)
    · obtain ⟨s1, hts1, hh1⟩ := ht hxA
      have e1 := app_same_edge hRapp huv hts1 hxR (head_mem hh1)
      rcases Sym2.eq_iff.mp e1 with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · obtain ⟨s2, hts2, hh2⟩ := ht hzA
        have e2 := app_same_edge hRapp hvw hts2 hzR (head_mem hh2)
        rcases Sym2.eq_iff.mp e2 with ⟨h, -⟩ | ⟨-, h⟩
        · exact huv.ne h.symm
        · exact hwu h
      · exact hxN (rung_head_N hRc hts1 hh1)
    · have e1 := app_same_edge hRapp huv hab hxR (hsub' hxA)
      have e2 := app_same_edge hRapp hvw hab hzR (hsub' hzA)
      have e := e1.trans e2.symm
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact huv.ne h
      · exact hwu h.symm
  obtain ⟨P, hP, hPF, p₁, p₂, h₁, h₂, hout⟩ := SPGT.S58.crst_5_8 G hG J hJ R hRapp F hFc
    (fun f hf hfa => hFd f hf (hsub hfa)) hnl (fun f hf hmaj => hsat f hf R hRc hmaj.2)
  have hp1F : p₁ ∈ F := hPF p₁ (head_mem h₁)
  have hp2F : p₂ ∈ F := hPF p₂ (last_mem h₂)
  rcases hout with ⟨c₁, c₂, hc₁, hc₂, hnb, hd₁, hd₂, hoth⟩ | ⟨b₁, b₂, r₁, r₂, hb, hr1, hr2, hcase⟩
  · exact absurd (SPGT.S58.outcome1_enlargement G hG J hJ R hRapp hRnd P hP
      (fun z hz hza => hFd z (hPF z hz) (hsub hza)) p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth) hnoE
  have hr2' : (R b₂ b₁).head? = some r₂ := by
    rw [(hRc b₁ b₂ hb).2, List.head?_reverse]; exact hr2
  rcases hcase with ⟨hpa, ⟨y, hyR, hyr, hpy⟩, hothers⟩ | ⟨hpa, hpb, -, -⟩ |
      ⟨heq, hp, -, -⟩ | ⟨-, hpa, hpb, -, -⟩
  · have hvb := vb hJ hS hv hRc hRapp hb hr1 hp1F hpa
    subst hvb
    have hFP := a_full hJ hS hmin hRc hRapp hP hPF h₁ h₂ hb hr1 hpa hyR hyr hpy
    obtain ⟨q, hqF, hqx⟩ := hxX.2
    have hqP : q ∈ P := by
      have : q ∈ ({y | y ∈ P} : Set V) := hFP ▸ hqF
      exact this
    have hxr : x ≠ r₁ := by
      intro e; subst e; exact hxN (rung_head_N hRc hb hr1)
    rcases hothers q hqP x ⟨u, v, huv, hxR⟩ hxr hqx with ⟨-, hxN'⟩ | ⟨-, hxR'⟩
    · exact absurd (appN_sub_N hRc hxN') hxN
    · have e := app_same_edge hRapp hb huv hxR' hxR
      have hb2 : b₂ = u := by
        rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h.symm huv.ne
        · exact h
      subst hb2
      refine ⟨P, p₁, p₂, hP, hFP, h₁, h₂, ?_, ?_⟩
      · intro y hy hne
        exact hpa y hy (fun e => hne (e ▸ hr1))
      · intro q hq y hy hne hadj
        have hqP : q ∈ P := by
          have : q ∈ ({y | y ∈ P} : Set V) := hFP ▸ hq
          exact this
        exact hothers q hqP y hy (fun e => hne (e ▸ hr1)) hadj
  · exact absurd ((vb hJ hS hv hRc hRapp hb hr1 hp1F hpa).symm.trans
      (vb hJ hS hv hRc hRapp hb.symm hr2' hp2F hpb)) hb.ne
  · subst heq
    have h1 := vb hJ hS hv hRc hRapp hb hr1 hp1F (fun y hy hyr => hp y (Or.inl hy) hyr (by
      intro e; subst e
      exact appN_not_on hRapp hb hr1 hy hyr (last_mem hr2)))
    have h2 := vb hJ hS hv hRc hRapp hb.symm hr2' hp1F (fun y hy hyr => hp y (Or.inr hy) (by
      intro e; subst e
      apply appN_not_on hRapp hb.symm hr2' hy hyr
      rw [(hRc b₁ b₂ hb).2]
      exact List.mem_reverse.mpr (head_mem hr1)) hyr)
    exact absurd (h1.symm.trans h2) hb.ne
  · exact absurd ((vb hJ hS hv hRc hRapp hb hr1 hp1F hpa).symm.trans
      (vb hJ hS hv hRc hRapp hb.symm hr2' hp2F hpb)) hb.ne

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

section
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}

theorem extend_gen [Fintype W] (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v)
    (F : Set V) (A : W → V → Prop) (hAF : ∀ a y, A a y → y ∈ F) (hAuv : ∀ a y, A a y → a = u ∨ a = v)
    (f₀ : V) (hf₀ : f₀ ∈ F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hrung : ∀ f ∈ F, ∃ Q, IsRung G (fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)})
      (fun a => N a ∪ {y | A a y}) u v Q ∧ f ∈ Q)
    (hdisj : ∀ w x, J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x → ∀ f ∈ F, ∀ z ∈ S w x, ¬ G.Adj f z)
    (hu : ∀ w, J.Adj u w → w ≠ v → ∀ f ∈ F, ∀ z ∈ S u w, (G.Adj f z ↔ A u f ∧ z ∈ N u))
    (hv : ∀ w, J.Adj v w → w ≠ u → ∀ f ∈ F, ∀ z ∈ S v w, (G.Adj f z ↔ A v f ∧ z ∈ N v)) :
    ¬ IsMaximalSS J G S N := by
  intro hmax
  set S' : W → W → Set V := fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)} with hS'
  set N' : W → Set V := fun a => N a ∪ {y | A a y} with hN'
  have hNsub : ∀ a, ∀ z ∈ N a, z ∈ ssVerts J S := by
    intro a z hz
    obtain ⟨c, hac, hc⟩ := hS.2.2.1 a z hz
    exact ⟨a, c, hac, hc⟩
  have hSsub : ∀ a b, J.Adj a b → ∀ z ∈ S a b, z ∈ ssVerts J S := fun a b h z hz => ⟨a, b, h, hz⟩
  have hFN : ∀ f ∈ F, ∀ a, f ∉ N a := fun f hf a h => hFd f hf (hNsub a f h)
  have hFS : ∀ f ∈ F, ∀ a b, J.Adj a b → f ∉ S a b := fun f hf a b h hm => hFd f hf (hSsub a b h f hm)
  have hyN' : ∀ a y, y ∉ F → (y ∈ N' a ↔ y ∈ N a) := by
    intro a y hy
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd (hAF a y h) hy
    · exact fun h => Or.inl h
  have hFN' : ∀ a y, y ∈ F → (y ∈ N' a ↔ A a y) := by
    intro a y hy
    constructor
    · rintro (h | h)
      · exact absurd h (hFN y hy a)
      · exact h
    · exact fun h => Or.inr h
  have old_rung : ∀ a b, J.Adj a b → ∀ Q, IsRung G S N a b Q → IsRung G S' N' a b Q := by
    intro a b hab Q hQ
    obtain ⟨hP, hSm, hNa, hNb⟩ := hQ
    refine ⟨hP, fun z hz => Or.inl (hSm z hz), fun z hz => ?_, fun z hz => ?_⟩
    · rw [hyN' a z (fun h => hFS z h a b hab (hSm z hz))]; exact hNa z hz
    · rw [hyN' b z (fun h => hFS z h a b hab (hSm z hz))]; exact hNb z hz
  have hsym' : ∀ a b, J.Adj a b → S' a b = S' b a := by
    intro a b hab
    simp only [hS', hS.1 a b hab, Sym2.eq_swap (a := a) (b := b)]
  have hS'strip : IsStripSystem J G S' N' := by
    refine ⟨hsym', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d hab hcd hne
      rw [Set.disjoint_left]
      rintro z (hz | ⟨hzF, hz1⟩) (hz' | ⟨hzF', hz2⟩)
      · exact Set.disjoint_left.mp (hS.2.1 a b c d hab hcd hne) hz hz'
      · exact hFS z hzF' a b hab hz
      · exact hFS z hzF c d hcd hz'
      · exact hne (hz1.trans hz2.symm)
    · rintro a z (hz | hz)
      · obtain ⟨c, hac, hc⟩ := hS.2.2.1 a z hz
        exact ⟨c, hac, Or.inl hc⟩
      · rcases hAuv a z hz with rfl | rfl
        · exact ⟨v, huv, Or.inr ⟨hAF _ z hz, rfl⟩⟩
        · exact ⟨u, huv.symm, Or.inr ⟨hAF _ z hz, Sym2.eq_swap⟩⟩
    · rintro a b hab z (hz | ⟨hzF, he⟩)
      · obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 a b hab z hz
        exact ⟨Q, old_rung a b hab Q hQ, hzQ⟩
      · obtain ⟨Q, hQ, hzQ⟩ := hrung z hzF
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Q, hQ, hzQ⟩
        · exact ⟨Q.reverse, rung_reverse' (hsym' b a huv) hQ, List.mem_reverse.mpr hzQ⟩
    · intro a b c d hab hcd h1 h2 h3 h4
      rintro y (hy | ⟨hyF, hy1⟩) z (hz | ⟨hzF, hz1⟩)
      · exact hS.2.2.2.2.1 a b c d hab hcd h1 h2 h3 h4 y hy z hz
      · rcases Sym2.eq_iff.mp hz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro hadj; exact hdisj a b hab (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) z hzF y hy hadj.symm
        · intro hadj; exact hdisj a b hab (Ne.symm h2) (Ne.symm h4) (Ne.symm h1) (Ne.symm h3) z hzF y hy hadj.symm
      · rcases Sym2.eq_iff.mp hy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdisj c d hcd h1 h2 h3 h4 y hyF z hz
        · exact hdisj c d hcd h3 h4 h1 h2 y hyF z hz
      · exfalso
        rcases Sym2.eq_iff.mp (hy1.trans hz1.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h1 rfl
        · exact h2 rfl
    · intro a b c hab hac hbc
      have step : ∀ b c, J.Adj a b → J.Adj a c → b ≠ c → ∀ y ∈ F, s(a, b) = s(u, v) →
          ∀ z ∈ S a c, (G.Adj y z ↔ y ∈ N' a ∧ z ∈ N' a) := by
        intro b c hab hac hbc y hyF he z hz
        have hzF : z ∉ F := fun h => hFS z h a c hac hz
        rw [hyN' a z hzF, hFN' a y hyF]
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu c hac (Ne.symm hbc) y hyF z hz
        · exact hv c hac (Ne.symm hbc) y hyF z hz
      rintro y (hy | ⟨hyF, hy1⟩) z (hz | ⟨hzF, hz1⟩)
      · have hyF : y ∉ F := fun h => hFS y h a b hab hy
        have hzF : z ∉ F := fun h => hFS z h a c hac hz
        rw [hyN' a y hyF, hyN' a z hzF]
        exact hS.2.2.2.2.2.1 a b c hab hac hbc y hy z hz
      · rw [G.adj_comm, and_comm]
        exact step c b hac hab (Ne.symm hbc) z hzF hz1 y hy
      · exact step b c hab hac hbc y hyF hy1 z hz
      · exfalso
        rcases Sym2.eq_iff.mp (hy1.trans hz1.symm) with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact hbc h
        · exact hab.ne rfl
    · obtain ⟨Rs, hRs, hcyc⟩ := hS.2.2.2.2.2.2
      exact ⟨Rs, fun a b hab => ⟨old_rung a b hab _ (hRs a b hab).1, (hRs a b hab).2⟩, hcyc⟩
  apply hmax.2
  refine ⟨S', N', hS'strip, ?_, ?_, ?_⟩
  · rw [Set.ssubset_iff_of_subset]
    · refine ⟨f₀, ⟨u, v, huv, Or.inr ⟨hf₀, rfl⟩⟩, hFd f₀ hf₀⟩
    · rintro z ⟨a, b, hab, hz⟩; exact ⟨a, b, hab, Or.inl hz⟩
  · intro a b hab
    ext z
    constructor
    · rintro ⟨hz | ⟨hzF, -⟩, hzS⟩
      · exact hz
      · exact absurd hzS (hFd z hzF)
    · intro hz; exact ⟨Or.inl hz, a, b, hab, hz⟩
  · intro a z hz; exact Or.inl hz

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

structure Hyp {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (S : W → W → Set V) (N : W → Set V) (F : Set V) : Prop where
  hG : IsBerge G
  hJ : IsThreeConn J
  hmax : IsMaximalSS J G S N
  hnoE : ¬ EnlargementAppearsNondeg J G
  hK4 : IsK4Graph J → IsNondegenerateSS J G S N
  happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R)
  hFc : IsConnectedSet G F
  hFd : ∀ f ∈ F, f ∉ ssVerts J S
  hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x}
  hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S))

structure Trav {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (F : Set V) (R : W → W → List V)
    (i j : W) (p q : V) (P : List V) : Prop where
  adj : J.Adj i j
  path : IsInducedPath G P
  cover : {y | y ∈ P} = F
  hd : P.head? = some p
  tl : P.getLast? = some q
  u1 : ∀ w, J.Adj i w → w ≠ j → ∀ f ∈ F, ∀ y ∈ R i w, (G.Adj f y ↔ f = p ∧ (R i w).head? = some y)
  u2 : ∀ w, J.Adj j w → w ≠ i → ∀ f ∈ F, ∀ y ∈ R j w, (G.Adj f y ↔ f = q ∧ (R j w).head? = some y)
  u3 : ∀ u v, J.Adj u v → u ≠ i → u ≠ j → v ≠ i → v ≠ j → ∀ f ∈ F, ∀ y ∈ R u v, ¬ G.Adj f y

def Broad {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (F : Set V) (S : W → W → Set V)
    (R : W → W → List V) : Prop :=
  ∃ a b c d, J.Adj a b ∧ J.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    (∃ x ∈ attachments G F (ssVerts J S), x ∈ R a b) ∧ (∃ x ∈ attachments G F (ssVerts J S), x ∈ R c d)

theorem sym2_left_mem {W : Type*} {t s a b : W} (h : s(t, s) = s(a, b)) : t = a ∨ t = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1

section
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {F : Set V} {R : W → W → List V}

theorem trav_symm {i j : W} {p q : V} {P : List V} (h : Trav J G F R i j p q P) :
    Trav J G F R j i q p P.reverse :=
  ⟨h.adj.symm, ip_reverse h.path, by rw [← h.cover]; ext y; simp,
    by rw [List.head?_reverse]; exact h.tl, by rw [List.getLast?_reverse]; exact h.hd, h.u2, h.u1,
    fun u v huv h1 h2 h3 h4 => h.u3 u v huv h2 h1 h4 h3⟩

theorem side_aux (hRapp : IsAppearance J G R) {a b : W} (hab : J.Adj a b) {w : W} (haw : J.Adj a w)
    (hwb : w ≠ b) {y : V} (hy : y ∈ R a w) :
    y ∉ R a b ∧ (y ∈ appN J R a → (R a w).head? = some y) ∧ y ∉ appN J R b := by
  refine ⟨fun h => hwb (sym2_same_left (app_same_edge hRapp haw hab hy h) haw.ne), ?_, ?_⟩
  · rintro ⟨w', haw', hh⟩
    have := sym2_same_left (app_same_edge hRapp haw' haw (head_mem hh) hy) haw'.ne
    subst this; exact hh
  · rintro ⟨w', hbw', hh⟩
    rcases Sym2.eq_iff.mp (app_same_edge hRapp hbw' haw (head_mem hh) hy) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hab.ne h1.symm
    · exact hwb h1.symm

theorem mk_trav (hRapp : IsAppearance J G R) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {P : List V} {p₁ p₂ : V}
    (hP : IsInducedPath G P) (hPF : {y | y ∈ P} = F) (h₁ : P.head? = some p₁)
    (h₂ : P.getLast? = some p₂)
    (hc1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y, (R b₁ w).head? = some y → G.Adj p₁ y)
    (hc2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y, (R b₂ w).head? = some y → G.Adj p₂ y)
    (hoth : ∀ f ∈ F, ∀ y ∈ appVerts J R, y ∉ R b₁ b₂ → G.Adj f y →
      (f = p₁ ∧ y ∈ appN J R b₁) ∨ (f = p₂ ∧ y ∈ appN J R b₂)) :
    Trav J G F R b₁ b₂ p₁ p₂ P := by
  have hrev : ∀ y, y ∈ R b₂ b₁ ↔ y ∈ R b₁ b₂ := by
    intro y; rw [(hRapp.1 b₁ b₂ hb).2, List.mem_reverse]
  refine ⟨hb, hP, hPF, h₁, h₂, ?_, ?_, ?_⟩
  · intro w haw hwb f hf y hy
    obtain ⟨h1, h2, h3⟩ := side_aux hRapp hb haw hwb hy
    constructor
    · intro hfy
      rcases hoth f hf y ⟨b₁, w, haw, hy⟩ h1 hfy with ⟨e, hN⟩ | ⟨-, hN⟩
      · exact ⟨e, h2 hN⟩
      · exact absurd hN h3
    · rintro ⟨rfl, hh⟩; exact hc1 w haw hwb y hh
  · intro w hbw hwa f hf y hy
    obtain ⟨h1, h2, h3⟩ := side_aux hRapp hb.symm hbw hwa hy
    constructor
    · intro hfy
      rcases hoth f hf y ⟨b₂, w, hbw, hy⟩ (fun h => h1 ((hrev y).mpr h)) hfy with ⟨-, hN⟩ | ⟨e, hN⟩
      · exact absurd hN h3
      · exact ⟨e, h2 hN⟩
    · rintro ⟨rfl, hh⟩; exact hc2 w hbw hwa y hh
  · intro u v huv h1 h2 h3 h4 f hf y hy hfy
    have hyn : y ∉ R b₁ b₂ := by
      intro h
      rcases sym2_left_mem (app_same_edge hRapp huv hb hy h) with e | e
      · exact h1 e
      · exact h2 e
    rcases hoth f hf y ⟨u, v, huv, hy⟩ hyn hfy with ⟨-, ⟨w', hw', hh⟩⟩ | ⟨-, ⟨w', hw', hh⟩⟩
    · rcases Sym2.eq_iff.mp (app_same_edge hRapp huv hw' hy (head_mem hh)) with ⟨e, -⟩ | ⟨-, e'⟩
      · exact h1 e
      · exact h3 e'
    · rcases Sym2.eq_iff.mp (app_same_edge hRapp huv hw' hy (head_mem hh)) with ⟨e, -⟩ | ⟨-, e'⟩
      · exact h2 e
      · exact h4 e'

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem full_bcd {W V : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {J : SimpleGraph W} (hJ : IsThreeConn J) {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) {F : Set V}
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R)
    {P : List V} (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F) {p₁ p₂ : V}
    (hp1 : p₁ ∈ P) (hp2 : p₂ ∈ P) {b₁ b₂ : W} (hb : J.Adj b₁ b₂)
    (hc1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y, (R b₁ w).head? = some y → G.Adj p₁ y)
    (hc2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y, (R b₂ w).head? = some y → G.Adj p₂ y) :
    {z | z ∈ P} = F := by
  by_contra hne
  have hloc' := hmin {z | z ∈ P} (fun z hz => hPF z hz) hne (conn_of_path G P hP)
  obtain ⟨w1, w2, h1a, h2a, hw12, hw1, hw2⟩ := two_nbrs_ne J hJ b₁ b₂
  obtain ⟨w3, h3a, hw3⟩ := nbr_ne J hJ b₂ b₁
  obtain ⟨x1, hx1⟩ := head_exists (hRc b₁ w1 h1a).1.1.1
  obtain ⟨x2, hx2⟩ := head_exists (hRc b₁ w2 h2a).1.1.1
  obtain ⟨x3, hx3⟩ := head_exists (hRc b₂ w3 h3a).1.1.1
  have hx1S : x1 ∈ S b₁ w1 := (hRc b₁ w1 h1a).1.2.1 x1 (head_mem hx1)
  have hx2S : x2 ∈ S b₁ w2 := (hRc b₁ w2 h2a).1.2.1 x2 (head_mem hx2)
  have hx3S : x3 ∈ S b₂ w3 := (hRc b₂ w3 h3a).1.2.1 x3 (head_mem hx3)
  have hA1 : x1 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, w1, h1a, hx1S⟩, p₁, hp1, hc1 w1 h1a hw1 x1 hx1⟩
  have hA2 : x2 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, w2, h2a, hx2S⟩, p₁, hp1, hc1 w2 h2a hw2 x2 hx2⟩
  have hA3 : x3 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₂, w3, h3a, hx3S⟩, p₂, hp2, hc2 w3 h3a hw3 x3 hx3⟩
  rcases hloc' with ⟨t, ht⟩ | ⟨c, d, hcd, hcdS⟩
  · have e1 := ss_N_end hS h1a (ht hA1) hx1S
    have e2 := ss_N_end hS h2a (ht hA2) hx2S
    have htb : t = b₁ := by
      rcases e1 with h | h
      · exact h
      · rcases e2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hw12
    subst htb
    rcases ss_N_end hS h3a (ht hA3) hx3S with h | h
    · exact hb.ne h
    · exact hw3 h.symm
  · have e1 := ss_same_edge hS h1a hcd hx1S (hcdS hA1)
    have e2 := ss_same_edge hS h2a hcd hx2S (hcdS hA2)
    exact hw12 (sym2_same_left (e1.trans e2.symm) h1a.ne)

theorem one_elem {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) {p : V}
    (h₁ : P.head? = some p) (h₂ : P.getLast? = some p) : ∀ f ∈ P, f = p := by
  rcases P with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl hP.1
  · intro f hf
    simp at hf h₁
    rw [hf, h₁]
  · exact absurd rfl (head_ne_last_of_len hP.2.1 (by simp) h₁ h₂)

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}

theorem trav_exists (H : Hyp G J S N F) {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R)
    (hB : Broad J G F S R) : ∃ i j p q P, Trav J G F R i j p q P := by
  have hS := H.hmax.1
  have hRapp := (H.happ R hR).1
  have hRnd := (H.happ R hR).2
  have hsub := choice_app_sub (fun u v h => (hR u v h).1)
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, ⟨x, hxX, hxR⟩, ⟨x', hx'X, hx'R⟩⟩ := hB
  have hxA : x ∈ attachments G F (appVerts J R) := ⟨⟨a, b, hab, hxR⟩, hxX.2⟩
  have hx'A : x' ∈ attachments G F (appVerts J R) := ⟨⟨c, d, hcd, hx'R⟩, hx'X.2⟩
  have hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R)) := by
    rintro (⟨t, ht⟩ | ⟨e, f', hef, hsub'⟩)
    · obtain ⟨s1, hts1, hh1⟩ := ht hxA
      obtain ⟨s2, hts2, hh2⟩ := ht hx'A
      rcases sym2_left_mem (app_same_edge hRapp hts1 hab (head_mem hh1) hxR) with rfl | rfl <;>
      rcases sym2_left_mem (app_same_edge hRapp hts2 hcd (head_mem hh2) hx'R) with h | h
      · exact hac h
      · exact had h
      · exact hbc h
      · exact hbd h
    · have e := (app_same_edge hRapp hab hef hxR (hsub' hxA)).trans
        (app_same_edge hRapp hcd hef hx'R (hsub' hx'A)).symm
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact hac h
      · exact had h
  obtain ⟨P, hP, hPF, p₁, p₂, h₁, h₂, hout⟩ := SPGT.S58.crst_5_8 G H.hG J H.hJ R hRapp F H.hFc
    (fun f hf hfa => H.hFd f hf (hsub hfa)) hnl (fun f hf hmaj => H.hsat f hf R hR hmaj.2)
  have hp1P : p₁ ∈ P := head_mem h₁
  have hp2P : p₂ ∈ P := last_mem h₂
  rcases hout with ⟨c₁, c₂, hc₁, hc₂, hnb, hd₁, hd₂, hoth⟩ | ⟨b₁, b₂, r₁, r₂, hb, hr1, hr2, hcase⟩
  · exact absurd (SPGT.S58.outcome1_enlargement G H.hG J H.hJ R hRapp hRnd P hP
      (fun z hz hza => H.hFd z (hPF z hz) (hsub hza)) p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth) H.hnoE
  have hr2' : (R b₂ b₁).head? = some r₂ := by
    rw [(hR b₁ b₂ hb).2, List.head?_reverse]; exact hr2
  have hr1m : r₁ ∈ R b₁ b₂ := head_mem hr1
  have hr2m : r₂ ∈ R b₂ b₁ := head_mem hr2'
  have hr2m' : r₂ ∈ R b₁ b₂ := last_mem hr2

  have hn1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y, (R b₁ w).head? = some y → y ∉ R b₁ b₂ :=
    fun w h hw y hy => (side_aux hRapp hb h hw (head_mem hy)).1
  have hn2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y, (R b₂ w).head? = some y → y ∉ R b₁ b₂ := by
    intro w h hw y hy hyR
    apply (side_aux hRapp hb.symm h hw (head_mem hy)).1
    rw [(hR b₁ b₂ hb).2]; exact List.mem_reverse.mpr hyR
  rcases hcase with ⟨hpa, ⟨y, hyR, hyr, hpy⟩, hothers⟩ | ⟨hpa, hpb, hothers, -⟩ |
      ⟨heq, hp, hcl, -⟩ | ⟨-, hpa, hpb, hothers, -⟩
  · exfalso
    have hFP := a_full H.hJ hS H.hmin hR hRapp hP hPF h₁ h₂ hb hr1 hpa hyR hyr hpy
    have key : ∀ e1 e2, J.Adj e1 e2 → ∀ z ∈ attachments G F (ssVerts J S), z ∈ R e1 e2 →
        b₁ = e1 ∨ b₁ = e2 := by
      intro e1 e2 he z hzX hzR
      obtain ⟨f, hfF, hfz⟩ := hzX.2
      have hfP : f ∈ P := by
        have : f ∈ ({y | y ∈ P} : Set V) := hFP ▸ hfF
        exact this
      by_cases hzr : z = r₁
      · subst hzr
        exact sym2_left_mem (app_same_edge hRapp hb he hr1m hzR)
      · rcases hothers f hfP z ⟨e1, e2, he, hzR⟩ hzr hfz with ⟨-, ⟨w', hw', hh⟩⟩ | ⟨-, hz'⟩
        · exact sym2_left_mem (app_same_edge hRapp hw' he (head_mem hh) hzR)
        · exact sym2_left_mem (app_same_edge hRapp hb he hz' hzR)
    rcases key a b hab x hxX hxR with rfl | rfl <;>
    rcases key c d hcd x' hx'X hx'R with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  · have hc1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y, (R b₁ w).head? = some y → G.Adj p₁ y :=
      fun w h hw y hy => hpa y ⟨w, h, hy⟩ (fun e => hn1 w h hw y hy (e ▸ hr1m))
    have hc2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y, (R b₂ w).head? = some y → G.Adj p₂ y :=
      fun w h hw y hy => hpb y ⟨w, h, hy⟩ (fun e => hn2 w h hw y hy (e ▸ hr2m'))
    have hFP := full_bcd H.hJ hS H.hmin hR hP hPF hp1P hp2P hb hc1 hc2
    have hmemP : ∀ f, f ∈ F → f ∈ P := fun f hf => (Set.ext_iff.mp hFP f).mpr hf
    exact ⟨b₁, b₂, p₁, p₂, P, mk_trav hRapp hb hP hFP h₁ h₂ hc1 hc2
      (fun f hf y hy _ hfy => hothers f (hmemP f hf) y hy hfy)⟩
  · subst heq
    have hc1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y, (R b₁ w).head? = some y → G.Adj p₁ y :=
      fun w h hw y hy => hp y (Or.inl ⟨w, h, hy⟩) (fun e => hn1 w h hw y hy (e ▸ hr1m))
        (fun e => hn1 w h hw y hy (e ▸ hr2m'))
    have hc2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y, (R b₂ w).head? = some y → G.Adj p₁ y :=
      fun w h hw y hy => hp y (Or.inr ⟨w, h, hy⟩) (fun e => hn2 w h hw y hy (e ▸ hr1m))
        (fun e => hn2 w h hw y hy (e ▸ hr2m'))
    have hFP := full_bcd H.hJ hS H.hmin hR hP hPF hp1P hp2P hb hc1 hc2
    have hone := one_elem hP h₁ h₂
    refine ⟨b₁, b₂, p₁, p₁, P, mk_trav hRapp hb hP hFP h₁ h₂ hc1 hc2 ?_⟩
    intro f hf y hy hyn hfy
    have hfP : f ∈ P := (Set.ext_iff.mp hFP f).mpr hf
    have hfe := hone f hfP
    subst hfe
    rcases hcl y hy hfy with h | h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩
    · exact absurd h hyn
  · have hc1 : ∀ w, J.Adj b₁ w → w ≠ b₂ → ∀ y, (R b₁ w).head? = some y → G.Adj p₁ y :=
      fun w h hw y hy => hpa y ⟨w, h, hy⟩ (fun e => hn1 w h hw y hy (e ▸ hr1m))
    have hc2 : ∀ w, J.Adj b₂ w → w ≠ b₁ → ∀ y, (R b₂ w).head? = some y → G.Adj p₂ y :=
      fun w h hw y hy => hpb y ⟨w, h, hy⟩ (fun e => hn2 w h hw y hy (e ▸ hr2m'))
    have hFP := full_bcd H.hJ hS H.hmin hR hP hPF hp1P hp2P hb hc1 hc2
    have hmemP : ∀ f, f ∈ F → f ∈ P := fun f hf => (Set.ext_iff.mp hFP f).mpr hf
    exact ⟨b₁, b₂, p₁, p₂, P, mk_trav hRapp hb hP hFP h₁ h₂ hc1 hc2
      (fun f hf y hy hyn hfy => hothers f (hmemP f hf) y hy (fun e => hyn (e ▸ hr1m)) hfy)⟩

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem sym2_ne_cross {W : Type*} {i j x y : W} (hij : i ≠ j) (hiy : i ≠ y) : s(i, x) ≠ s(j, y) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
  · exact hij h
  · exact hiy h

theorem sym2_ne_same {W : Type*} {i x y : W} (hxy : x ≠ y) : s(i, x) ≠ s(i, y) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact hxy h
  · exact hxy (h2.trans h1)

theorem pick {W : Type*} (e : Sym2 W) {i j w1 w2 w3 w4 : W} (hij : i ≠ j) (h1j : w1 ≠ j)
    (h2j : w2 ≠ j) (h12 : w1 ≠ w2) (h3i : w3 ≠ i) (h4i : w4 ≠ i) (h34 : w3 ≠ w4) :
    ∃ wa wb, (wa = w1 ∨ wa = w2) ∧ (wb = w3 ∨ wb = w4) ∧ wa ≠ wb ∧ s(i, wa) ≠ e ∧ s(j, wb) ≠ e := by
  by_cases A1 : s(i, w1) = e
  · subst A1
    have n2 : s(i, w2) ≠ s(i, w1) := sym2_ne_same (Ne.symm h12)
    have n3 : s(j, w3) ≠ s(i, w1) := sym2_ne_cross (Ne.symm hij) (Ne.symm h1j)
    have n4 : s(j, w4) ≠ s(i, w1) := sym2_ne_cross (Ne.symm hij) (Ne.symm h1j)
    by_cases h23 : w2 = w3
    · exact ⟨w2, w4, Or.inr rfl, Or.inr rfl, h23 ▸ h34, n2, n4⟩
    · exact ⟨w2, w3, Or.inr rfl, Or.inl rfl, h23, n2, n3⟩
  · by_cases A3 : s(j, w3) = e
    · subst A3
      have n2 : s(i, w2) ≠ s(j, w3) := sym2_ne_cross hij (Ne.symm h3i)
      have n4 : s(j, w4) ≠ s(j, w3) := sym2_ne_same (Ne.symm h34)
      by_cases h14 : w1 = w4
      · exact ⟨w2, w4, Or.inr rfl, Or.inr rfl, h14 ▸ (Ne.symm h12), n2, n4⟩
      · exact ⟨w1, w4, Or.inl rfl, Or.inr rfl, h14, A1, n4⟩
    · by_cases h13 : w1 = w3
      · by_cases A4 : s(j, w4) = e
        · subst A4
          have n2 : s(i, w2) ≠ s(j, w4) := sym2_ne_cross hij (Ne.symm h4i)
          exact ⟨w2, w3, Or.inr rfl, Or.inl rfl, h13 ▸ (Ne.symm h12), n2, A3⟩
        · exact ⟨w1, w4, Or.inl rfl, Or.inr rfl, h13 ▸ h34, A1, A4⟩
      · exact ⟨w1, w3, Or.inl rfl, Or.inl rfl, h13, A1, A3⟩

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}

theorem trav_pF {R : W → W → List V} {i j : W} {p q : V} {P : List V}
    (hT : Trav J G F R i j p q P) : p ∈ F := (Set.ext_iff.mp hT.cover p).mp (head_mem hT.hd)

theorem trav_qF {R : W → W → List V} {i j : W} {p q : V} {P : List V}
    (hT : Trav J G F R i j p q P) : q ∈ F := (Set.ext_iff.mp hT.cover q).mp (last_mem hT.tl)

theorem trav_head_X {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {i j : W} {p q : V}
    {P : List V} (hT : Trav J G F R i j p q P) {w : W} (haw : J.Adj i w) (hwj : w ≠ j) {y : V}
    (hy : (R i w).head? = some y) : y ∈ attachments G F (ssVerts J S) :=
  ⟨⟨i, w, haw, (hR i w haw).1.2.1 y (head_mem hy)⟩, p, trav_pF hT,
    (hT.u1 w haw hwj p (trav_pF hT) y (head_mem hy)).mpr ⟨rfl, hy⟩⟩

theorem trav_X_iff {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {i j : W} {p q : V}
    {P : List V} (hT : Trav J G F R i j p q P) {w : W} (haw : J.Adj i w) (hwj : w ≠ j) {y : V}
    (hy : y ∈ R i w) : y ∈ attachments G F (ssVerts J S) ↔ (R i w).head? = some y := by
  constructor
  · rintro ⟨-, f, hf, hfy⟩
    exact ((hT.u1 w haw hwj f hf y hy).mp hfy).2
  · exact trav_head_X hR hT haw hwj

theorem trav_disj_X {R : W → W → List V} {i j : W} {p q : V} {P : List V}
    (hT : Trav J G F R i j p q P) {u v : W} (huv : J.Adj u v) (h1 : u ≠ i) (h2 : u ≠ j)
    (h3 : v ≠ i) (h4 : v ≠ j) {y : V} (hy : y ∈ R u v) : y ∉ attachments G F (ssVerts J S) := by
  rintro ⟨-, f, hf, hfy⟩
  exact hT.u3 u v huv h1 h2 h3 h4 f hf y hy hfy

theorem trav_meets {R : W → W → List V} {i j : W} {p q : V} {P : List V}
    (hT : Trav J G F R i j p q P) {u v : W} (huv : J.Adj u v)
    (hx : ∃ y ∈ R u v, y ∈ attachments G F (ssVerts J S)) : u = i ∨ u = j ∨ v = i ∨ v = j := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hyX⟩ := hx
  exact trav_disj_X hT huv h.1 h.2.1 h.2.2.1 h.2.2.2 hy hyX

theorem broad_update (H : Hyp G J S N F) {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R)
    {i j : W} {p q : V} {P : List V} (hT : Trav J G F R i j p q P) {R' : W → W → List V}
    {a b : W} (hagree : ∀ c d, s(c, d) ≠ s(a, b) → R' c d = R c d) : Broad J G F S R' := by
  obtain ⟨w1, w2, h1a, h2a, h12, h1j, h2j⟩ := two_nbrs_ne J H.hJ i j
  obtain ⟨w3, w4, h3a, h4a, h34, h3i, h4i⟩ := two_nbrs_ne J H.hJ j i
  obtain ⟨wa, wb, ha, hb, hab, hea, heb⟩ := pick s(a, b) hT.adj.ne h1j h2j h12 h3i h4i h34
  have hia : J.Adj i wa ∧ wa ≠ j := by
    rcases ha with rfl | rfl
    · exact ⟨h1a, h1j⟩
    · exact ⟨h2a, h2j⟩
  have hjb : J.Adj j wb ∧ wb ≠ i := by
    rcases hb with rfl | rfl
    · exact ⟨h3a, h3i⟩
    · exact ⟨h4a, h4i⟩
  obtain ⟨ya, hya⟩ := head_exists (hR i wa hia.1).1.1.1
  obtain ⟨yb, hyb⟩ := head_exists (hR j wb hjb.1).1.1.1
  exact ⟨i, wa, j, wb, hia.1, hjb.1, hT.adj.ne, Ne.symm hjb.2, hia.2, hab,
    ⟨ya, trav_head_X hR hT hia.1 hia.2 hya, by rw [hagree _ _ hea]; exact head_mem hya⟩,
    ⟨yb, trav_head_X hR (trav_symm hT) hjb.1 hjb.2 hyb, by rw [hagree _ _ heb]; exact head_mem hyb⟩⟩

theorem all_broad (H : Hyp G J S N F) {R0 : W → W → List V} (hR0 : IsChoiceOfRungs J G S N R0)
    (hB0 : Broad J G F S R0) : ∀ R, IsChoiceOfRungs J G S N R → Broad J G F S R := by
  classical
  have hS := H.hmax.1
  let D : (W → W → List V) → Finset (W × W) := fun R =>
    Finset.univ.filter (fun x => J.Adj x.1 x.2 ∧ R x.1 x.2 ≠ R0 x.1 x.2)
  suffices h : ∀ n, ∀ R, IsChoiceOfRungs J G S N R → (D R).card ≤ n → Broad J G F S R by
    intro R hR; exact h _ R hR le_rfl
  intro n
  induction n with
  | zero =>
    intro R hR hc
    have hD : D R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    have hag : ∀ a b, J.Adj a b → R a b = R0 a b := by
      intro a b hab
      by_contra hne
      have : (a, b) ∈ D R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hne⟩
      rw [hD] at this; simp at this
    obtain ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, ⟨x, hx, hxR⟩, ⟨x', hx', hx'R⟩⟩ := hB0
    exact ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, ⟨x, hx, by rw [hag a b hab]; exact hxR⟩,
      ⟨x', hx', by rw [hag c d hcd]; exact hx'R⟩⟩
  | succ n ih =>
    intro R hR hc
    by_cases hD : D R = ∅
    · exact ih R hR (by rw [hD]; simp)
    · obtain ⟨⟨a, b⟩, hab⟩ := Finset.nonempty_iff_ne_empty.mpr hD
      obtain ⟨-, hadj, hne⟩ := Finset.mem_filter.mp hab
      obtain ⟨Rm, hRm, hRmab, hRmo⟩ := choice_update hS hR hadj (hR0 a b hadj).1
      have hsubD : D Rm ⊆ (D R).erase (a, b) := by
        rintro ⟨c, d⟩ hcd
        obtain ⟨-, hcdadj, hcdne⟩ := Finset.mem_filter.mp hcd
        by_cases he : s(c, d) = s(a, b)
        · exfalso
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hcdne; exact hcdne hRmab
          · rw [h1, h2] at hcdne
            apply hcdne
            rw [(hRm a b hadj).2, (hR0 a b hadj).2, hRmab]
        · rw [hRmo c d he] at hcdne
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcdadj, hcdne⟩⟩
          intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact he rfl
      have hlt : (D Rm).card ≤ n := by
        have := Finset.card_le_card hsubD
        rw [Finset.card_erase_of_mem hab] at this
        omega
      have hBm := ih Rm hRm hlt
      obtain ⟨i, j, p, q, P, hT⟩ := trav_exists H hRm hBm
      exact broad_update H hRm hT (R' := R) (a := a) (b := b) (fun c d h => (hRmo c d h).symm)

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

section comb
variable {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W}

theorem closure_mem (hJ : IsThreeConn J) (T : Finset W) (hT : T.card ≤ 2) (A : Set W)
    (hA : ∀ x ∈ A, ∀ y, J.Adj x y → y ∉ T → y ∈ A) {a : W} (ha : a ∈ A) (haT : a ∉ T) {b : W}
    (hbT : b ∉ T) : b ∈ A := by
  have hc := hJ.2 T hT
  obtain ⟨p⟩ := hc.preconnected ⟨a, by simpa using haT⟩ ⟨b, by simpa using hbT⟩
  suffices h : ∀ (x y : ((↑T : Set W)ᶜ : Set W)) (w : (J.induce ((↑T : Set W)ᶜ)).Walk x y),
      x.1 ∈ A → y.1 ∈ A from h _ _ p ha
  intro x y w
  induction w with
  | nil => exact id
  | @cons x' y' z' h w ih =>
    intro hx
    have hv : y'.1 ∉ T := fun h => y'.2 (Finset.mem_coe.mpr h)
    exact ih (hA _ hx _ h hv)

theorem k4_of_card' (hJ : IsThreeConn J) (hc : Fintype.card W ≤ 4) : IsK4Graph J := by
  have h4 : Fintype.card W = 4 := le_antisymm hc hJ.1
  have hadj : ∀ x y, J.Adj x y ↔ x ≠ y := by
    intro x y
    refine ⟨fun h => h.ne, fun hxy => ?_⟩
    obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ x
    let T : Finset W := {x, v₁, v₂, v₃}
    have hT : T.card = 4 := by
      have n1 : x ≠ v₁ := h1.ne
      have n2 : x ≠ v₂ := h2.ne
      have n3 : x ≠ v₃ := h3.ne
      simp [T, n1, n2, n3, h12, h13, h23]
    have hu : T = Finset.univ := Finset.eq_univ_of_card T (by rw [hT, h4])
    have hy : y ∈ T := by rw [hu]; exact Finset.mem_univ y
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h1
    · exact h2
    · exact h3
  let e : W ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [SimpleGraph.top_adj, hadj, ne_eq, e.injective.eq_iff]

theorem k4_of_closed (hJ : IsThreeConn J) (a b c d : W)
    (hcl : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → ∀ y, J.Adj x y → (y = a ∨ y = b ∨ y = c ∨ y = d)) :
    (∀ w, w = a ∨ w = b ∨ w = c ∨ w = d) ∧ IsK4Graph J := by
  have hall : ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro w
    exact closure_mem hJ ∅ (by simp) {x | x = a ∨ x = b ∨ x = c ∨ x = d}
      (fun x hx y hxy _ => hcl x hx y hxy) (Or.inl rfl) (by simp) (by simp)
  refine ⟨hall, k4_of_card' hJ ?_⟩
  calc Fintype.card W = (Finset.univ : Finset W).card := rfl
    _ ≤ ({a, b, c, d} : Finset W).card := Finset.card_le_card (fun w _ => by
        rcases hall w with rfl | rfl | rfl | rfl <;> simp)
    _ ≤ 4 := Finset.card_le_four

theorem nb2 (hJ : IsThreeConn J) (z x y : W) (h : ∀ w, J.Adj z w → w ≠ x → w = y) : False := by
  obtain ⟨w1, w2, h1, h2, h12, h1x, h2x⟩ := two_nbrs_ne J hJ z x
  exact h12 ((h w1 h1 h1x).trans (h w2 h2 h2x).symm)

theorem nb_both (hJ : IsThreeConn J) (z x a b : W) (hab : a ≠ b)
    (h : ∀ w, J.Adj z w → w ≠ x → w = a ∨ w = b) : J.Adj z a ∧ J.Adj z b := by
  obtain ⟨w1, w2, h1, h2, h12, h1x, h2x⟩ := two_nbrs_ne J hJ z x
  rcases h w1 h1 h1x with rfl | rfl <;> rcases h w2 h2 h2x with rfl | rfl
  · exact absurd rfl h12
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩
  · exact absurd rfl h12

theorem combK4 (hJ : IsThreeConn J) {i j a b : W} (hij : J.Adj i j) (hab : J.Adj a b)
    (hne : s(i, j) ≠ s(a, b))
    (M1 : ∀ w, J.Adj i w → w ≠ j → i = a ∨ i = b ∨ w = a ∨ w = b)
    (M2 : ∀ w, J.Adj j w → w ≠ i → j = a ∨ j = b ∨ w = a ∨ w = b)
    (M3 : ∀ w, J.Adj a w → w ≠ b → a = i ∨ a = j ∨ w = i ∨ w = j)
    (M4 : ∀ w, J.Adj b w → w ≠ a → b = i ∨ b = j ∨ w = i ∨ w = j) :
    i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ J.Adj i a ∧ J.Adj i b ∧ J.Adj j a ∧ J.Adj j b ∧
      (∀ w, w = i ∨ w = j ∨ w = a ∨ w = b) ∧ IsK4Graph J := by
  have hia : i ≠ a := by
    rintro rfl
    have hjb : j ≠ b := by rintro rfl; exact hne rfl
    apply nb2 hJ j i b
    intro w hw hwi
    rcases M2 w hw hwi with h | h | h | h
    · exact absurd h hij.ne.symm
    · exact absurd h hjb
    · exact absurd h hwi
    · exact h
  have hib : i ≠ b := by
    rintro rfl
    have hja : j ≠ a := by rintro rfl; exact hne Sym2.eq_swap
    apply nb2 hJ j i a
    intro w hw hwi
    rcases M2 w hw hwi with h | h | h | h
    · exact absurd h hja
    · exact absurd h hij.ne.symm
    · exact h
    · exact absurd h hwi
  have hja : j ≠ a := by
    rintro rfl
    have hib' : i ≠ b := hib
    apply nb2 hJ i j b
    intro w hw hwj
    rcases M1 w hw hwj with h | h | h | h
    · exact absurd h hij.ne
    · exact absurd h hib'
    · exact absurd h hwj
    · exact h
  have hjb : j ≠ b := by
    rintro rfl
    apply nb2 hJ i j a
    intro w hw hwj
    rcases M1 w hw hwj with h | h | h | h
    · exact absurd h hia
    · exact absurd h hij.ne
    · exact h
    · exact absurd h hwj
  have Ni : ∀ w, J.Adj i w → w ≠ j → w = a ∨ w = b := by
    intro w hw hwj
    rcases M1 w hw hwj with h | h | h | h
    · exact absurd h hia
    · exact absurd h hib
    · exact Or.inl h
    · exact Or.inr h
  have Nj : ∀ w, J.Adj j w → w ≠ i → w = a ∨ w = b := by
    intro w hw hwi
    rcases M2 w hw hwi with h | h | h | h
    · exact absurd h hja
    · exact absurd h hjb
    · exact Or.inl h
    · exact Or.inr h
  have Na : ∀ w, J.Adj a w → w ≠ b → w = i ∨ w = j := by
    intro w hw hwb
    rcases M3 w hw hwb with h | h | h | h
    · exact absurd h.symm hia
    · exact absurd h.symm hja
    · exact Or.inl h
    · exact Or.inr h
  have Nb : ∀ w, J.Adj b w → w ≠ a → w = i ∨ w = j := by
    intro w hw hwa
    rcases M4 w hw hwa with h | h | h | h
    · exact absurd h.symm hib
    · exact absurd h.symm hjb
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨hia', hib'⟩ := nb_both hJ i j a b hab.ne Ni
  obtain ⟨hja', hjb'⟩ := nb_both hJ j i a b hab.ne Nj
  have hcl : ∀ x, (x = i ∨ x = j ∨ x = a ∨ x = b) → ∀ y, J.Adj x y →
      (y = i ∨ y = j ∨ y = a ∨ y = b) := by
    rintro x (rfl | rfl | rfl | rfl) y hy
    · by_cases h : y = j
      · exact Or.inr (Or.inl h)
      · rcases Ni y hy h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    · by_cases h : y = i
      · exact Or.inl h
      · rcases Nj y hy h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    · by_cases h : y = b
      · exact Or.inr (Or.inr (Or.inr h))
      · rcases Na y hy h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
    · by_cases h : y = a
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases Nb y hy h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
  obtain ⟨hall, hK⟩ := k4_of_closed hJ i j a b hcl
  exact ⟨hia, hib, hja, hjb, hia', hib', hja', hjb', hall, hK⟩

end comb

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}

theorem len_one {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {x y : W} (hxy : J.Adj x y)
    {z : V} (h1 : (R x y).head? = some z) (h2 : (R y x).head? = some z) : (R x y).length = 1 := by
  have h2' : (R x y).getLast? = some z := by
    rw [(hR x y hxy).2, List.head?_reverse] at h2; exact h2
  have hne := (hR x y hxy).1.1.1
  have hpos : 0 < (R x y).length := List.length_pos_iff.mpr hne
  by_contra h
  exact head_ne_last_of_len (hR x y hxy).1.1.2.1 (by omega) h1 h2' rfl

theorem cross_len2 {R R' : W → W → List V} (hR : IsChoiceOfRungs J G S N R)
    (hR' : IsChoiceOfRungs J G S N R') {i j a b : W} {p q p' q' : V} {P P' : List V}
    (hT : Trav J G F R i j p q P) (hT' : Trav J G F R' a b p' q' P') (hia : J.Adj i a)
    (haj : a ≠ j) (hib : i ≠ b) (heq : R' a i = R a i) : (R i a).length = 1 := by
  obtain ⟨y0, hy0⟩ := head_exists (hR' a i hia.symm).1.1.1
  have hy0X := trav_head_X hR' hT' hia.symm hib hy0
  have hy0m : y0 ∈ R i a := by
    have : y0 ∈ R a i := heq ▸ head_mem hy0
    rw [(hR i a hia).2] at this
    exact List.mem_reverse.mp this
  have h1 := (trav_X_iff hR hT hia haj hy0m).mp hy0X
  exact len_one hR hia h1 (heq ▸ hy0)

theorem trav_unique (H : Hyp G J S N F) {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R)
    {i j a b : W} {p q p' q' : V} {P P' : List V}
    (hT : Trav J G F R i j p q P) (hT' : Trav J G F R a b p' q' P') : s(i, j) = s(a, b) := by
  by_contra hne
  have Mgen : ∀ {c d e f : W} {r s : V} {Q : List V} {r' s' : V} {Q' : List V},
      Trav J G F R c d r s Q → Trav J G F R e f r' s' Q' →
      ∀ w, J.Adj c w → w ≠ d → c = e ∨ c = f ∨ w = e ∨ w = f := by
    intro c d e f r s Q r' s' Q' h1 h2 w hw hwd
    obtain ⟨y, hy⟩ := head_exists (hR c w hw).1.1.1
    exact trav_meets h2 hw ⟨y, head_mem hy, trav_head_X hR h1 hw hwd hy⟩
  obtain ⟨hia, hib, hja, hjb, hia', hib', hja', hjb', -, hK⟩ := combK4 H.hJ hT.adj hT'.adj hne
    (Mgen hT hT') (Mgen (trav_symm hT) hT') (Mgen hT' hT) (Mgen (trav_symm hT') hT)
  have l1 := cross_len2 hR hR hT hT' hia' (Ne.symm hja) hib rfl
  have l2 := cross_len2 hR hR hT (trav_symm hT') hib' (Ne.symm hjb) hia rfl
  have l3 := cross_len2 hR hR (trav_symm hT) hT' hja' (Ne.symm hia) hjb rfl
  have l4 := cross_len2 hR hR (trav_symm hT) (trav_symm hT') hjb' (Ne.symm hib) hja rfl
  apply (H.happ R hR).2 hK
  refine Or.inl ⟨hK, i, a, j, b, hia, hT.adj.ne, hib, Ne.symm hja, hT'.adj.ne, hjb, l1, ?_, ?_, ?_⟩
  · rw [(hR j a hja').2, List.length_reverse]; exact l3
  · exact l4
  · rw [(hR i b hib').2, List.length_reverse]; exact l2

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem sym2_ne_right {W : Type*} {a i u v : W} (h1 : i ≠ u) (h2 : i ≠ v) : s(a, i) ≠ s(u, v) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨-, h⟩
  · exact h2 h
  · exact h1 h

theorem sym2_ne_left {W : Type*} {a i u v : W} (h1 : a ≠ u) (h2 : a ≠ v) : s(a, i) ≠ s(u, v) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
  · exact h1 h
  · exact h2 h

theorem outside {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    {i j a b : W} (hij : J.Adj i j) (hab : a ≠ b)
    (Mi : ∀ w, J.Adj i w → w ≠ j → i = a ∨ i = b ∨ w = a ∨ w = b)
    (Mj : ∀ w, J.Adj j w → w ≠ i → j = a ∨ j = b ∨ w = a ∨ w = b)
    (hnot : ¬ ((i = a ∨ i = b) ∧ (j = a ∨ j = b))) : i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
  by_cases hia : i = a ∨ i = b
  · have hj : ¬ (j = a ∨ j = b) := fun h => hnot ⟨hia, h⟩
    push Not at hj
    exfalso
    rcases hia with rfl | rfl
    · apply nb2 hJ j i b
      intro w hw hwi
      rcases Mj w hw hwi with h | h | h | h
      · exact absurd h hj.1
      · exact absurd h hj.2
      · exact absurd h hwi
      · exact h
    · apply nb2 hJ j i a
      intro w hw hwi
      rcases Mj w hw hwi with h | h | h | h
      · exact absurd h hj.1
      · exact absurd h hj.2
      · exact h
      · exact absurd h hwi
  · push Not at hia
    by_cases hjb : j = a ∨ j = b
    · exfalso
      rcases hjb with rfl | rfl
      · apply nb2 hJ i j b
        intro w hw hwj
        rcases Mi w hw hwj with h | h | h | h
        · exact absurd h hia.1
        · exact absurd h hia.2
        · exact absurd h hwj
        · exact h
      · apply nb2 hJ i j a
        intro w hw hwj
        rcases Mi w hw hwj with h | h | h | h
        · exact absurd h hia.1
        · exact absurd h hia.2
        · exact h
        · exact absurd h hwj
    · push Not at hjb
      exact ⟨hia.1, hia.2, hjb.1, hjb.2⟩

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}

theorem opt (H : Hyp G J S N F) {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R)
    {i j : W} {p q : V} {P : List V} (hT : Trav J G F R i j p q P) {u v : W} (huv : J.Adj u v)
    {x : V} (hxX : x ∈ attachments G F (ssVerts J S)) (hxS : x ∈ S u v) :
    u = i ∨ u = j ∨ v = i ∨ v = j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hui, huj, hvi, hvj⟩ := hcon
  have hS := H.hmax.1
  obtain ⟨Qx, hQx, hxQ⟩ := hS.2.2.2.1 u v huv x hxS
  obtain ⟨R', hR', hR'uv, hR'o⟩ := choice_update hS hR huv hQx
  have hB' := broad_update H hR hT (R' := R') (a := u) (b := v) hR'o
  have hxR' : x ∈ R' u v := by rw [hR'uv]; exact hxQ
  have key : ∀ a b p' q' P', Trav J G F R' a b p' q' P' → (a = u ∨ a = v) → False := by
    intro a b p' q' P' hT' hau
    have hab := hT'.adj
    have Mi : ∀ w, J.Adj i w → w ≠ j → i = a ∨ i = b ∨ w = a ∨ w = b := by
      intro w hw hwj
      obtain ⟨y, hy⟩ := head_exists (hR i w hw).1.1.1
      have hyR' : y ∈ R' i w := by
        rw [hR'o i w (sym2_ne_left (Ne.symm hui) (Ne.symm hvi))]; exact head_mem hy
      exact trav_meets hT' hw ⟨y, hyR', trav_head_X hR hT hw hwj hy⟩
    have Mj : ∀ w, J.Adj j w → w ≠ i → j = a ∨ j = b ∨ w = a ∨ w = b := by
      intro w hw hwi
      obtain ⟨y, hy⟩ := head_exists (hR j w hw).1.1.1
      have hyR' : y ∈ R' j w := by
        rw [hR'o j w (sym2_ne_left (Ne.symm huj) (Ne.symm hvj))]; exact head_mem hy
      exact trav_meets hT' hw ⟨y, hyR', trav_head_X hR (trav_symm hT) hw hwi hy⟩
    have Muv : u = a ∨ u = b ∨ v = a ∨ v = b := trav_meets hT' huv ⟨x, hxR', hxX⟩
    have hnot : ¬ ((i = a ∨ i = b) ∧ (j = a ∨ j = b)) := by
      rintro ⟨hi, hj⟩
      have hcov : (a = i ∨ a = j) ∧ (b = i ∨ b = j) := by
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hT.adj.ne
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
        · exact ⟨Or.inr rfl, Or.inl rfl⟩
        · exact absurd rfl hT.adj.ne
      rcases Muv with h | h | h | h
      · rcases hcov.1 with h' | h'
        · exact hui (h.trans h')
        · exact huj (h.trans h')
      · rcases hcov.2 with h' | h'
        · exact hui (h.trans h')
        · exact huj (h.trans h')
      · rcases hcov.1 with h' | h'
        · exact hvi (h.trans h')
        · exact hvj (h.trans h')
      · rcases hcov.2 with h' | h'
        · exact hvi (h.trans h')
        · exact hvj (h.trans h')
    obtain ⟨hia, hib, hja, hjb⟩ := outside H.hJ hT.adj hab.ne Mi Mj hnot
    have Ni : ∀ w, J.Adj i w → w ≠ j → w = a ∨ w = b := by
      intro w hw hwj
      rcases Mi w hw hwj with h | h | h | h
      · exact absurd h hia
      · exact absurd h hib
      · exact Or.inl h
      · exact Or.inr h
    have Nj : ∀ w, J.Adj j w → w ≠ i → w = a ∨ w = b := by
      intro w hw hwi
      rcases Mj w hw hwi with h | h | h | h
      · exact absurd h hja
      · exact absurd h hjb
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨hia', hib'⟩ := nb_both H.hJ i j a b hab.ne Ni
    obtain ⟨hja', hjb'⟩ := nb_both H.hJ j i a b hab.ne Nj
    have Ngen : ∀ {c d : W} {r s : V} {Q : List V}, Trav J G F R' c d r s Q → c ≠ i → c ≠ j →
        ∀ y, J.Adj c y → y ≠ d → y = i ∨ y = j ∨ s(c, y) = s(u, v) := by
      intro c d r s Q hTc hci hcj y hy hyd
      by_contra hc
      push Not at hc
      obtain ⟨y1, hy1⟩ := head_exists (hR' c y hy).1.1.1
      have hX1 := trav_head_X hR' hTc hy hyd hy1
      rw [hR'o c y hc.2.2] at hy1
      exact trav_disj_X hT hy hci hcj hc.1 hc.2.1 (head_mem hy1) hX1
    have Na := Ngen hT' (Ne.symm hia) (Ne.symm hja)
    have Nb := Ngen (trav_symm hT') (Ne.symm hib) (Ne.symm hjb)
    have hnei : ∀ c, s(c, i) ≠ s(u, v) := fun c => sym2_ne_right (Ne.symm hui) (Ne.symm hvi)
    have hnej : ∀ c, s(c, j) ≠ s(u, v) := fun c => sym2_ne_right (Ne.symm huj) (Ne.symm hvj)
    have l1 := cross_len2 hR hR' hT hT' hia' (Ne.symm hja) hib (hR'o a i (hnei a))
    have l2 := cross_len2 hR hR' hT (trav_symm hT') hib' (Ne.symm hjb) hia (hR'o b i (hnei b))
    have l3 := cross_len2 hR hR' (trav_symm hT) hT' hja' (Ne.symm hia) hjb (hR'o a j (hnej a))
    have l4 := cross_len2 hR hR' (trav_symm hT) (trav_symm hT') hjb' (Ne.symm hib) hja
      (hR'o b j (hnej b))
    by_cases hE : s(u, v) = s(a, b)
    · have hcl : ∀ z, (z = i ∨ z = j ∨ z = a ∨ z = b) → ∀ y, J.Adj z y →
          (y = i ∨ y = j ∨ y = a ∨ y = b) := by
        rintro z (rfl | rfl | rfl | rfl) y hy
        · by_cases h : y = j
          · exact Or.inr (Or.inl h)
          · rcases Ni y hy h with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inr h'))
        · by_cases h : y = i
          · exact Or.inl h
          · rcases Nj y hy h with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inr h'))
        · by_cases h : y = b
          · exact Or.inr (Or.inr (Or.inr h))
          · rcases Na y hy h with h' | h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact absurd (sym2_same_left (h'.trans hE).symm hab.ne).symm h
        · by_cases h : y = a
          · exact Or.inr (Or.inr (Or.inl h))
          · rcases Nb y hy h with h' | h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact absurd (sym2_same_left ((h'.trans hE).trans Sym2.eq_swap).symm hab.ne.symm).symm h
      obtain ⟨-, hK⟩ := k4_of_closed H.hJ i j a b hcl
      apply (H.happ R hR).2 hK
      refine Or.inl ⟨hK, i, a, j, b, hia, hT.adj.ne, hib, Ne.symm hja, hab.ne, hjb, l1, ?_, ?_, ?_⟩
      · rw [(hR j a hja').2, List.length_reverse]; exact l3
      · exact l4
      · rw [(hR i b hib').2, List.length_reverse]; exact l2
    · obtain ⟨y0, hy0⟩ : ∃ y0, s(u, v) = s(a, y0) := by
        rcases hau with rfl | rfl
        · exact ⟨v, rfl⟩
        · exact ⟨u, Sym2.eq_swap⟩
      have hy0a : y0 ≠ a := by
        rintro rfl
        rcases Sym2.eq_iff.mp hy0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact huv.ne (h1.trans h2.symm)
        · exact huv.ne (h1.trans h2.symm)
      have hy0i : y0 ≠ i := by
        rintro rfl
        rcases Sym2.eq_iff.mp hy0 with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hvi h2
        · exact hui h1
      have hy0j : y0 ≠ j := by
        rintro rfl
        rcases Sym2.eq_iff.mp hy0 with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hvj h2
        · exact huj h1
      have hy0b : y0 ≠ b := by rintro rfl; exact hE hy0
      have Nb' : ∀ y, J.Adj b y → y ≠ a → y = i ∨ y = j := by
        intro y hy hya
        rcases Nb y hy hya with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          rcases Sym2.eq_iff.mp (h.trans hy0) with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hab.ne h1.symm
          · exact hy0b h1.symm
      have hmem := closure_mem H.hJ {a} (by simp) {z | z = i ∨ z = j ∨ z = b}
        (by
          rintro z (rfl | rfl | rfl) y hy hyT
          · have hya : y ≠ a := by simpa using hyT
            by_cases h : y = j
            · exact Or.inr (Or.inl h)
            · rcases Ni y hy h with h' | h'
              · exact absurd h' hya
              · exact Or.inr (Or.inr h')
          · have hya : y ≠ a := by simpa using hyT
            by_cases h : y = i
            · exact Or.inl h
            · rcases Nj y hy h with h' | h'
              · exact absurd h' hya
              · exact Or.inr (Or.inr h')
          · have hya : y ≠ a := by simpa using hyT
            rcases Nb' y hy hya with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h'))
        (a := i) (Or.inl rfl) (by simpa using hia) (b := y0) (by simpa using hy0a)
      rcases hmem with h | h | h
      · exact hy0i h
      · exact hy0j h
      · exact hy0b h
  obtain ⟨a, b, p', q', P', hT'⟩ := trav_exists H hR' hB'
  rcases trav_meets hT' huv ⟨x, hxR', hxX⟩ with h | h | h | h
  · exact key a b p' q' P' hT' (Or.inl h.symm)
  · exact key b a q' p' P'.reverse (trav_symm hT') (Or.inl h.symm)
  · exact key a b p' q' P' hT' (Or.inr h.symm)
  · exact key b a q' p' P'.reverse (trav_symm hT') (Or.inr h.symm)

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}

theorem trav_norm {R : W → W → List V} {i j c d : W} {p' q' : V} {P' : List V}
    (hT' : Trav J G F R c d p' q' P') (e : s(c, d) = s(i, j)) :
    ∃ p'' q'' P'', Trav J G F R i j p'' q'' P'' := by
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p', q', P', hT'⟩
  · exact ⟨q', p', P'.reverse, trav_symm hT'⟩

theorem side_lemma (H : Hyp G J S N F) {R0 : W → W → List V} (hR0 : IsChoiceOfRungs J G S N R0)
    {i j : W} {p q : V} {P : List V} (hT : Trav J G F R0 i j p q P)
    (HA : ∀ R, IsChoiceOfRungs J G S N R → ∀ c d p' q' P', Trav J G F R c d p' q' P' →
      s(c, d) = s(i, j))
    {w : W} (hiw : J.Adj i w) (hwj : w ≠ j) {f : V} (hf : f ∈ F) {z : V} (hz : z ∈ S i w) :
    G.Adj f z ↔ f = p ∧ z ∈ N i := by
  have hS := H.hmax.1
  obtain ⟨Qz, hQz, hzQ⟩ := hS.2.2.2.1 i w hiw z hz
  obtain ⟨R', hR', hR'iw, hR'o⟩ := choice_update hS hR0 hiw hQz
  have hB' := broad_update H hR0 hT (R' := R') (a := i) (b := w) hR'o
  obtain ⟨c, d, p', q', P', hT'⟩ := trav_exists H hR' hB'
  obtain ⟨p'', q'', P'', hT''⟩ := trav_norm hT' (HA R' hR' c d p' q' P' hT')
  obtain ⟨w2, hiw2, hw2j, hw2w⟩ := nbr_ne2 J H.hJ i j w
  obtain ⟨y2, hy2⟩ := head_exists (hR0 i w2 hiw2).1.1.1
  have heq2 : R' i w2 = R0 i w2 := hR'o i w2 (sym2_ne_same hw2w)
  have hpy2 : G.Adj p y2 := (hT.u1 w2 hiw2 hw2j p (trav_pF hT) y2 (head_mem hy2)).mpr ⟨rfl, hy2⟩
  have hpp : p = p'' :=
    ((hT''.u1 w2 hiw2 hw2j p (trav_pF hT) y2 (by rw [heq2]; exact head_mem hy2)).mp hpy2).1
  have hzR' : z ∈ R' i w := by rw [hR'iw]; exact hzQ
  rw [hT''.u1 w hiw hwj f hf z hzR', hR'iw, ← hpp, ← hQz.2.2.1 z hzQ]

theorem disj_lemma (H : Hyp G J S N F) {R0 : W → W → List V} (hR0 : IsChoiceOfRungs J G S N R0)
    {i j : W} {p q : V} {P : List V} (hT : Trav J G F R0 i j p q P)
    (HA : ∀ R, IsChoiceOfRungs J G S N R → ∀ c d p' q' P', Trav J G F R c d p' q' P' →
      s(c, d) = s(i, j))
    {u v : W} (huv : J.Adj u v) (h1 : u ≠ i) (h2 : u ≠ j) (h3 : v ≠ i) (h4 : v ≠ j)
    {f : V} (hf : f ∈ F) {z : V} (hz : z ∈ S u v) : ¬ G.Adj f z := by
  have hS := H.hmax.1
  obtain ⟨Qz, hQz, hzQ⟩ := hS.2.2.2.1 u v huv z hz
  obtain ⟨R', hR', hR'uv, hR'o⟩ := choice_update hS hR0 huv hQz
  have hB' := broad_update H hR0 hT (R' := R') (a := u) (b := v) hR'o
  obtain ⟨c, d, p', q', P', hT'⟩ := trav_exists H hR' hB'
  obtain ⟨p'', q'', P'', hT''⟩ := trav_norm hT' (HA R' hR' c d p' q' P' hT')
  exact hT''.u3 u v huv h1 h2 h3 h4 f hf z (by rw [hR'uv]; exact hzQ)

theorem ext_contra (H : Hyp G J S N F) {R0 : W → W → List V} (hR0 : IsChoiceOfRungs J G S N R0)
    {i j : W} {p q : V} {P : List V} (hT : Trav J G F R0 i j p q P)
    (HA : ∀ R, IsChoiceOfRungs J G S N R → ∀ c d p' q' P', Trav J G F R c d p' q' P' →
      s(c, d) = s(i, j)) : False := by
  have hS := H.hmax.1
  have hij := hT.adj
  have HA' : ∀ R, IsChoiceOfRungs J G S N R → ∀ c d p' q' P', Trav J G F R c d p' q' P' →
      s(c, d) = s(j, i) := fun R hR c d p' q' P' h => (HA R hR c d p' q' P' h).trans Sym2.eq_swap
  have hmemF : ∀ z, z ∈ P ↔ z ∈ F := fun z => Set.ext_iff.mp hT.cover z
  have hFN : ∀ f ∈ F, ∀ a, f ∉ N a := by
    intro f hf a h
    obtain ⟨c, hac, hc⟩ := hS.2.2.1 a f h
    exact H.hFd f hf ⟨a, c, hac, hc⟩
  let A : W → V → Prop := fun a y => (y = p ∧ a = i) ∨ (y = q ∧ a = j)
  have hAi : ∀ y, A i y ↔ y = p := by
    intro y
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h hij.ne
    · intro h; exact Or.inl ⟨h, rfl⟩
  have hAj : ∀ y, A j y ↔ y = q := by
    intro y
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h hij.ne.symm
      · exact h
    · intro h; exact Or.inr ⟨h, rfl⟩
  apply extend_gen hS hij F A
    (by rintro a y (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [trav_pF hT, trav_qF hT])
    (by rintro a y (⟨-, rfl⟩ | ⟨-, rfl⟩); exacts [Or.inl rfl, Or.inr rfl])
    p (trav_pF hT) H.hFd ?_ ?_ ?_ ?_ H.hmax
  · intro f hf
    refine ⟨P, ⟨hT.path, fun z hz => Or.inr ⟨(hmemF z).mp hz, rfl⟩, fun z hz => ?_, fun z hz => ?_⟩,
      (hmemF f).mpr hf⟩
    · have hzF := (hmemF z).mp hz
      show z ∈ N i ∪ {y | A i y} ↔ _
      rw [hT.hd]
      constructor
      · rintro (h | h)
        · exact absurd h (hFN z hzF i)
        · rw [(hAi z).mp h]
      · intro h
        exact Or.inr ((hAi z).mpr (Option.some_inj.mp h).symm)
    · have hzF := (hmemF z).mp hz
      show z ∈ N j ∪ {y | A j y} ↔ _
      rw [hT.tl]
      constructor
      · rintro (h | h)
        · exact absurd h (hFN z hzF j)
        · rw [(hAj z).mp h]
      · intro h
        exact Or.inr ((hAj z).mpr (Option.some_inj.mp h).symm)
  · intro u v huv h1 h2 h3 h4 f hf z hz
    exact disj_lemma H hR0 hT HA huv (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) hf hz
  · intro w hiw hwj f hf z hz
    rw [side_lemma H hR0 hT HA hiw hwj hf hz, hAi f]
  · intro w hjw hwi f hf z hz
    rw [side_lemma H hR0 (trav_symm hT) HA' hjw hwi hf hz, hAj f]

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

structure K4Set {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (F : Set V)
    (S : W → W → Set V) (h i j k : W) : Prop where
  hi : h ≠ i
  hj : h ≠ j
  hk : h ≠ k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  aHI : J.Adj h i
  aHJ : J.Adj h j
  aHK : J.Adj h k
  aIJ : J.Adj i j
  aIK : J.Adj i k
  aJK : J.Adj j k
  all : ∀ w, w = h ∨ w = i ∨ w = j ∨ w = k
  K4 : IsK4Graph J
  xHI : ∀ z ∈ S h i, z ∉ attachments G F (ssVerts J S)
  xJK : ∀ z ∈ S j k, z ∉ attachments G F (ssVerts J S)

section
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {F : Set V} {S : W → W → Set V}

theorem K4Set.swap1 {h i j k : W} (K : K4Set J G F S h i j k)
    (hsym : ∀ a b, J.Adj a b → S a b = S b a) : K4Set J G F S i h j k :=
  ⟨K.hi.symm, K.ij, K.ik, K.hj, K.hk, K.jk, K.aHI.symm, K.aIJ, K.aIK, K.aHJ, K.aHK, K.aJK,
    fun w => by rcases K.all w with h | h | h | h <;> tauto, K.K4,
    fun z hz => K.xHI z (by rw [hsym h i K.aHI]; exact hz), K.xJK⟩

theorem K4Set.swap2 {h i j k : W} (K : K4Set J G F S h i j k)
    (hsym : ∀ a b, J.Adj a b → S a b = S b a) : K4Set J G F S h i k j :=
  ⟨K.hi, K.hk, K.hj, K.ik, K.ij, K.jk.symm, K.aHI, K.aHK, K.aHJ, K.aIK, K.aIJ, K.aJK.symm,
    fun w => by rcases K.all w with h | h | h | h <;> tauto, K.K4,
    K.xHI, fun z hz => K.xJK z (by rw [hsym j k K.aJK]; exact hz)⟩

theorem K4Set.swap3 {h i j k : W} (K : K4Set J G F S h i j k) : K4Set J G F S j k h i :=
  ⟨K.jk, K.hj.symm, K.ij.symm, K.hk.symm, K.ik.symm, K.hi, K.aJK, K.aHJ.symm, K.aIJ.symm,
    K.aHK.symm, K.aIK.symm, K.aHI,
    fun w => by rcases K.all w with h | h | h | h <;> tauto, K.K4, K.xJK, K.xHI⟩

end

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}

theorem cross_bad {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {c d : W} {p q : V}
    {P : List V} (hT : Trav J G F R c d p q P) {w : W} (hcw : J.Adj c w) (hwd : w ≠ d)
    (hx : ∀ z ∈ S c w, z ∉ attachments G F (ssVerts J S)) : False := by
  obtain ⟨y, hy⟩ := head_exists (hR c w hcw).1.1.1
  exact hx y ((hR c w hcw).1.2.1 y (head_mem hy)) (trav_head_X hR hT hcw hwd hy)

theorem trav_set (hS : IsStripSystem J G S N) {h i j k : W} (K : K4Set J G F S h i j k)
    {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {c d : W} {p q : V} {P : List V}
    (hT : Trav J G F R c d p q P) : s(c, d) = s(h, i) ∨ s(c, d) = s(j, k) := by
  have xIH : ∀ z ∈ S i h, z ∉ attachments G F (ssVerts J S) :=
    fun z hz => K.xHI z (by rw [hS.1 h i K.aHI]; exact hz)
  have xKJ : ∀ z ∈ S k j, z ∉ attachments G F (ssVerts J S) :=
    fun z hz => K.xJK z (by rw [hS.1 j k K.aJK]; exact hz)
  rcases K.all c with rfl | rfl | rfl | rfl
  · by_cases hd : d = i
    · subst hd; exact Or.inl rfl
    · exact (cross_bad hR hT K.aHI (Ne.symm hd) K.xHI).elim
  · by_cases hd : d = h
    · subst hd; exact Or.inl Sym2.eq_swap
    · exact (cross_bad hR hT K.aHI.symm (Ne.symm hd) xIH).elim
  · by_cases hd : d = k
    · subst hd; exact Or.inr rfl
    · exact (cross_bad hR hT K.aJK (Ne.symm hd) K.xJK).elim
  · by_cases hd : d = j
    · subst hd; exact Or.inr Sym2.eq_swap
    · exact (cross_bad hR hT K.aJK.symm (Ne.symm hd) xKJ).elim

theorem two_update (hS : IsStripSystem J G S N) {Rb : W → W → List V}
    (hRb : IsChoiceOfRungs J G S N Rb) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    (hne : s(c, d) ≠ s(a, b)) {Q1 Q2 : List V} (hQ1 : IsRung G S N a b Q1)
    (hQ2 : IsRung G S N c d Q2) :
    ∃ R, IsChoiceOfRungs J G S N R ∧ R a b = Q1 ∧ R c d = Q2 := by
  obtain ⟨R1, hR1, hR1ab, -⟩ := choice_update hS hRb hab hQ1
  obtain ⟨R2, hR2, hR2cd, hR2o⟩ := choice_update hS hR1 hcd hQ2
  exact ⟨R2, hR2, by rw [hR2o a b (Ne.symm hne), hR1ab], hR2cd⟩

theorem strip_iff {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {a b : W} {p q : V}
    {P : List V} (hT : Trav J G F R a b p q P) {w : W} (haw : J.Adj a w) (hwb : w ≠ b)
    {Q : List V} (hRQ : R a w = Q) (hQ : IsRung G S N a w Q) {z : V} (hz : z ∈ Q) :
    z ∈ attachments G F (ssVerts J S) ↔ z ∈ N a := by
  rw [trav_X_iff hR hT haw hwb (hRQ ▸ hz), hRQ, hQ.2.2.1 z hz]

theorem len_via {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {a b : W} (hab : J.Adj a b)
    {y : V} (hy : (R b a).head? = some y) (hyX : y ∈ attachments G F (ssVerts J S))
    (hfact : ∀ z ∈ S a b, z ∈ attachments G F (ssVerts J S) → z ∈ N a) : (R a b).length = 1 := by
  have hyab : y ∈ R a b := by
    have := head_mem hy
    rw [(hR a b hab).2] at this
    exact List.mem_reverse.mp this
  have hyN := hfact y ((hR a b hab).1.2.1 y hyab) hyX
  exact len_one hR hab (((hR a b hab).1.2.2.1 y hyab).mp hyN) hy

variable (TA : ∀ R, IsChoiceOfRungs J G S N R → ∃ c d p q P, Trav J G F R c d p q P)
include TA

theorem trav_hi (hS : IsStripSystem J G S N) {h i j k : W} (K : K4Set J G F S h i j k)
    {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R)
    (hlast : ∀ y, (R h j).getLast? = some y → y ∉ attachments G F (ssVerts J S)) :
    ∃ p q P, Trav J G F R h i p q P := by
  obtain ⟨c, d, p, q, P, hT⟩ := TA R hR
  rcases trav_set hS K hR hT with e | e
  · exact trav_norm hT e
  · obtain ⟨p', q', P', hT'⟩ := trav_norm hT e
    exfalso
    obtain ⟨y, hy⟩ := head_exists (hR j h K.aHJ.symm).1.1.1
    have hyX := trav_head_X hR hT' K.aHJ.symm K.hk hy
    rw [(hR h j K.aHJ).2, List.head?_reverse] at hy
    exact hlast y hy hyX

theorem step2 (hS : IsStripSystem J G S N) {h i j k : W} (K : K4Set J G F S h i j k)
    {Rb : W → W → List V} (hRb : IsChoiceOfRungs J G S N Rb) {Rr : List V}
    (hRr : IsRung G S N h j Rr)
    (hlast : ∀ y, Rr.getLast? = some y → y ∉ attachments G F (ssVerts J S)) :
    (∀ z ∈ S h k, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N h) ∧
    (∀ z ∈ S i j, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N i) ∧
    (∀ z ∈ S i k, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N i) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 h k K.aHK z hz
    obtain ⟨R, hR, hRhj, hRhk⟩ := two_update hS hRb K.aHJ K.aHK (sym2_ne_same K.jk.symm) hRr hQ
    obtain ⟨p, q, P, hT⟩ := trav_hi TA hS K hR (by rw [hRhj]; exact hlast)
    exact strip_iff hR hT K.aHK K.ik.symm hRhk hQ hzQ
  · obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 i j K.aIJ z hz
    obtain ⟨R, hR, hRhj, hRij⟩ := two_update hS hRb K.aHJ K.aIJ
      (sym2_ne_left K.hi.symm K.ij) hRr hQ
    obtain ⟨p, q, P, hT⟩ := trav_hi TA hS K hR (by rw [hRhj]; exact hlast)
    exact strip_iff hR (trav_symm hT) K.aIJ K.hj.symm hRij hQ hzQ
  · obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 i k K.aIK z hz
    obtain ⟨R, hR, hRhj, hRik⟩ := two_update hS hRb K.aHJ K.aIK
      (sym2_ne_left K.hi.symm K.ij) hRr hQ
    obtain ⟨p, q, P, hT⟩ := trav_hi TA hS K hR (by rw [hRhj]; exact hlast)
    exact strip_iff hR (trav_symm hT) K.aIK K.hk.symm hRik hQ hzQ

theorem step3 (H : Hyp G J S N F) {h i j k : W} (K : K4Set J G F S h i j k)
    {Rb : W → W → List V} (hRb : IsChoiceOfRungs J G S N Rb)
    (f1 : ∀ z ∈ S h j, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N h)
    (f2 : ∀ z ∈ S h k, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N h)
    (f3 : ∀ z ∈ S i j, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N i)
    (f4 : ∀ z ∈ S i k, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N i) : False := by
  have hS := H.hmax.1
  have HA : ∀ R, IsChoiceOfRungs J G S N R → ∀ c d p' q' P', Trav J G F R c d p' q' P' →
      s(c, d) = s(h, i) := by
    intro R hR c d p' q' P' hT
    rcases trav_set hS K hR hT with e | e
    · exact e
    · exfalso
      obtain ⟨p'', q'', P'', hT'⟩ := trav_norm hT e
      obtain ⟨y1, hy1⟩ := head_exists (hR j h K.aHJ.symm).1.1.1
      obtain ⟨y2, hy2⟩ := head_exists (hR j i K.aIJ.symm).1.1.1
      obtain ⟨y3, hy3⟩ := head_exists (hR k h K.aHK.symm).1.1.1
      obtain ⟨y4, hy4⟩ := head_exists (hR k i K.aIK.symm).1.1.1
      have l1 := len_via hR K.aHJ hy1 (trav_head_X hR hT' K.aHJ.symm K.hk hy1)
        (fun z hz hzX => (f1 z hz).mp hzX)
      have l2 := len_via hR K.aIJ hy2 (trav_head_X hR hT' K.aIJ.symm K.ik hy2)
        (fun z hz hzX => (f3 z hz).mp hzX)
      have l3 := len_via hR K.aHK hy3
        (trav_head_X hR (trav_symm hT') K.aHK.symm K.hj hy3) (fun z hz hzX => (f2 z hz).mp hzX)
      have l4 := len_via hR K.aIK hy4
        (trav_head_X hR (trav_symm hT') K.aIK.symm K.ij hy4) (fun z hz hzX => (f4 z hz).mp hzX)
      apply (H.happ R hR).2 K.K4
      refine Or.inl ⟨K.K4, h, j, i, k, K.hj, K.hi, K.hk, K.ij.symm, K.jk, K.ik, l1, ?_, l4, ?_⟩
      · rw [(hR i j K.aIJ).2, List.length_reverse]; exact l2
      · rw [(hR h k K.aHK).2, List.length_reverse]; exact l3
  obtain ⟨c, d, p, q, P, hT⟩ := TA Rb hRb
  obtain ⟨p', q', P', hT'⟩ := trav_norm hT (HA Rb hRb c d p q P hT)
  exact ext_contra H hRb hT' HA

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem hole_of_path' {V : Type*} (G : SimpleGraph V) (y : V) (Q : List V)
    (hQ : IsInducedPath G Q) (h3 : 3 ≤ Q.length) (hy : y ∉ Q)
    (hadj : ∀ k (hk : k < Q.length), (G.Adj y Q[k] ↔ k = 0 ∨ k = Q.length - 1)) :
    IsHole G (y :: Q) := by
  refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hy, hQ.2.1⟩, ?_⟩
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem, List.length_cons]
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [List.getElem_cons_zero, SimpleGraph.irrefl, false_iff]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj j (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro (h | h)
      · left; omega
      · right; rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · left; omega
      · right
        by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hadj i (by omega), Nat.mod_eq_of_lt (show 0 + 1 < Q.length + 1 by omega)]
    constructor
    · rintro (h | h)
      · right; omega
      · left; rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · left; omega
  · simp only [List.getElem_cons_succ]
    have := hQ.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    constructor
    · rintro (h | h)
      · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · left
        rcases Nat.lt_or_ge (i + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega
      · right
        rcases Nat.lt_or_ge (j + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega

theorem last_of_len1 {V : Type*} {l : List V} (h : l.length = 1) : l.getLast? = l.head? := by
  match l, h with
  | [_], _ => rfl

section
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {J : SimpleGraph W} {S : W → W → Set V} {N : W → Set V} {F : Set V}
variable (TA : ∀ R, IsChoiceOfRungs J G S N R → ∃ c d p q P, Trav J G F R c d p q P)
include TA

theorem core (H : Hyp G J S N F) {h i j k : W} (K : K4Set J G F S h i j k)
    {Rb : W → W → List V} (hRb : IsChoiceOfRungs J G S N Rb) {Rr : List V}
    (hRr : IsRung G S N h j Rr) (hlen : 2 ≤ Rr.length)
    (hlast : ∀ y, Rr.getLast? = some y → y ∉ attachments G F (ssVerts J S)) : False := by
  have hS := H.hmax.1
  have hsym : ∀ a b, J.Adj a b → S a b = S b a := fun a b h => hS.1 a b h
  obtain ⟨f2, f3, f4⟩ := step2 TA hS K hRb hRr hlast
  have notf1 : ¬ (∀ z ∈ S h j, z ∈ attachments G F (ssVerts J S) ↔ z ∈ N h) :=
    fun f1 => step3 TA H K hRb f1 f2 f3 f4
  have last_out : ∀ {a b : W} {Q : List V}, IsRung G S N a b Q → Q.length ≠ 1 →
      (∀ z ∈ S a b, z ∈ attachments G F (ssVerts J S) → z ∈ N a) →
      (2 ≤ Q.length ∧ ∀ y, Q.getLast? = some y → y ∉ attachments G F (ssVerts J S)) := by
    intro a b Q hQ hne hfact
    have hpos : 0 < Q.length := List.length_pos_iff.mpr hQ.1.1
    refine ⟨by omega, fun y hy hyX => ?_⟩
    have hyN := hfact y (hQ.2.1 y (last_mem hy)) hyX
    have hhd := (hQ.2.2.1 y (last_mem hy)).mp hyN
    exact head_ne_last_of_len hQ.1.2.1 (by omega) hhd hy rfl
  have lenIJ : ∀ Q, IsRung G S N i j Q → Q.length = 1 := by
    intro Q hQ
    by_contra hne
    obtain ⟨h2, hl⟩ := last_out hQ hne (fun z hz hzX => (f3 z hz).mp hzX)
    exact notf1 (step2 TA hS (K.swap1 hsym) hRb hQ hl).2.1
  have lenHK : ∀ Q, IsRung G S N h k Q → Q.length = 1 := by
    intro Q hQ
    by_contra hne
    obtain ⟨h2, hl⟩ := last_out hQ hne (fun z hz hzX => (f2 z hz).mp hzX)
    exact notf1 (step2 TA hS (K.swap2 hsym) hRb hQ hl).1
  have lenIK : ∀ Q, IsRung G S N i k Q → Q.length = 1 := by
    intro Q hQ
    by_contra hne
    obtain ⟨h2, hl⟩ := last_out hQ hne (fun z hz hzX => (f4 z hz).mp hzX)
    exact notf1 (step2 TA hS ((K.swap1 hsym).swap2 hsym) hRb hQ hl).2.2

  obtain ⟨Rf, hRf, hRfhj, -⟩ := choice_update hS hRb K.aHJ hRr
  obtain ⟨p, q, P, hT⟩ := trav_hi TA hS K hRf (by rw [hRfhj]; exact hlast)
  have lij := lenIJ (Rf i j) (hRf i j K.aIJ).1
  have lhk := lenHK (Rf h k) (hRf h k K.aHK).1
  have lik := lenIK (Rf i k) (hRf i k K.aIK).1

  have hodd : Rr.length % 2 = 1 := by
    obtain ⟨col, hcol⟩ := (H.happ Rf hRf).1.2.2.2.2
    have e1 := hcol h j K.aHJ
    have e2 := hcol j i K.aIJ.symm
    have e3 := hcol i k K.aIK
    have e4 := hcol k h K.aHK.symm
    rw [hRfhj] at e1
    rw [(hRf i j K.aIJ).2, List.length_reverse, lij] at e2
    rw [lik] at e3
    rw [(hRf h k K.aHK).2, List.length_reverse, lhk] at e4
    push_cast at e2 e3 e4
    have h' : (Rr.length : ZMod 2) = 1 := by linear_combination -e1 + e2 - e3 + e4
    have := (ZMod.natCast_eq_natCast_iff' Rr.length 1 2).mp (by rw [h']; simp)
    simpa using this

  have hR'ex : ∃ Q, IsRung G S N h j Q ∧
      ∀ y, Q.head? = some y → y ∉ attachments G F (ssVerts J S) := by
    push Not at notf1
    obtain ⟨z, hz, hzn⟩ := notf1
    obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 h j K.aHJ z hz
    rcases hzn with ⟨hzX, hzN⟩ | ⟨hzX, hzN⟩
    swap
    · refine ⟨Q, hQ, fun y hy hyX => ?_⟩
      have h1 := (hQ.2.2.1 z hzQ).mp hzN
      rw [hy] at h1
      rw [Option.some_inj.mp h1] at hyX
      exact hzX hyX
    · by_cases hhd : ∀ y, Q.head? = some y → y ∉ attachments G F (ssVerts J S)
      · exact ⟨Q, hQ, hhd⟩
      · exfalso
        push Not at hhd
        obtain ⟨y, hy, hyX⟩ := hhd
        obtain ⟨R3, hR3, hR3hj, -⟩ := choice_update hS hRb K.aHJ hQ
        obtain ⟨c, d, p', q', P', hT3⟩ := TA R3 hR3
        rcases trav_set hS K hR3 hT3 with e | e
        · obtain ⟨_, _, _, hT3'⟩ := trav_norm hT3 e
          have h1 := (trav_X_iff hR3 hT3' K.aHJ K.ij.symm (by rw [hR3hj]; exact hzQ)).mp hzX
          rw [hR3hj] at h1
          exact hzN ((hQ.2.2.1 z hzQ).mpr h1)
        · obtain ⟨_, _, _, hT3'⟩ := trav_norm hT3 e
          have hrev : R3 j h = Q.reverse := by rw [(hR3 h j K.aHJ).2, hR3hj]
          have hz' := (trav_X_iff hR3 hT3' K.aHJ.symm K.hk
            (by rw [hrev]; exact List.mem_reverse.mpr hzQ)).mp hzX
          have hy' := (trav_X_iff hR3 hT3' K.aHJ.symm K.hk
            (by rw [hrev]; exact List.mem_reverse.mpr (head_mem hy))).mp hyX
          rw [hz'] at hy'
          have hzy : z = y := Option.some_inj.mp hy'
          subst hzy
          exact hzN ((hQ.2.2.1 z hzQ).mpr hy)
  obtain ⟨R', hR', hR'hd⟩ := hR'ex
  obtain ⟨Rg, hRg, hRghj, hRgo⟩ := choice_update hS hRf K.aHJ hR'
  obtain ⟨c, d, p', q', P', hTg⟩ := TA Rg hRg
  have hTjk : ∃ p'' q'' P'', Trav J G F Rg j k p'' q'' P'' := by
    rcases trav_set hS K hRg hTg with e | e
    · exfalso
      obtain ⟨_, _, _, hTg'⟩ := trav_norm hTg e
      obtain ⟨y, hy⟩ := head_exists hR'.1.1
      exact hR'hd y hy (trav_head_X hRg hTg' K.aHJ K.ij.symm (by rw [hRghj]; exact hy))
    · exact trav_norm hTg e
  obtain ⟨p'', q'', P'', hT'⟩ := hTjk
  have hkh : s(k, h) ≠ s(h, j) := sym2_ne_left K.hk.symm K.jk.symm
  have hki : s(k, i) ≠ s(h, j) := sym2_ne_left K.hk.symm K.jk.symm
  obtain ⟨zhk, hzhk⟩ := head_exists (hRf h k K.aHK).1.1.1
  obtain ⟨zik, hzik⟩ := head_exists (hRf i k K.aIK).1.1.1
  have hgkh : (Rg k h).head? = some zhk := by
    rw [hRgo k h hkh, (hRf h k K.aHK).2, List.head?_reverse, last_of_len1 lhk]; exact hzhk
  have hgki : (Rg k i).head? = some zik := by
    rw [hRgo k i hki, (hRf i k K.aIK).2, List.head?_reverse, last_of_len1 lik]; exact hzik
  have hq'1 : G.Adj q'' zhk :=
    (hT'.u2 h K.aHK.symm K.hj q'' (trav_qF hT') zhk (head_mem hgkh)).mpr ⟨rfl, hgkh⟩
  have hq'2 : G.Adj q'' zik :=
    (hT'.u2 i K.aIK.symm K.ij q'' (trav_qF hT') zik (head_mem hgki)).mpr ⟨rfl, hgki⟩
  have e1 : q'' = p :=
    ((hT.u1 k K.aHK K.ik.symm q'' (trav_qF hT') zhk (head_mem hzhk)).mp hq'1).1
  have e2 : q'' = q :=
    ((hT.u2 k K.aIK K.hk.symm q'' (trav_qF hT') zik (head_mem hzik)).mp hq'2).1
  have hpq : p = q := e1.symm.trans e2

  obtain ⟨zij, hzij⟩ := head_exists (hRf i j K.aIJ).1.1.1
  have hzijS : zij ∈ S i j := (hRf i j K.aIJ).1.2.1 zij (head_mem hzij)
  have hzijN : zij ∈ N j := ((hRf i j K.aIJ).1.2.2.2 zij (head_mem hzij)).mpr
    (by rw [last_of_len1 lij]; exact hzij)
  have hne_ij_hj : s(i, j) ≠ s(h, j) := sym2_ne_left K.hi.symm K.ij
  have hzijn : zij ∉ Rr := by
    intro hm
    exact hne_ij_hj (ss_same_edge hS K.aIJ K.aHJ hzijS (hRr.2.1 zij hm))
  have hadjx : ∀ x ∈ Rr, G.Adj x zij ↔ Rr.getLast? = some x := by
    intro x hx
    have hxS : x ∈ S j h := by rw [← hsym h j K.aHJ]; exact hRr.2.1 x hx
    have hzS : zij ∈ S j i := by rw [← hsym i j K.aIJ]; exact hzijS
    rw [hS.2.2.2.2.2.1 j h i K.aHJ.symm K.aIJ.symm K.hi x hxS zij hzS, ← hRr.2.2.2 x hx]
    exact ⟨fun h => h.1, fun h => ⟨h, hzijN⟩⟩
  have hQ := ip_append_single hRr.1 hzijn hadjx
  have hpF := trav_pF hT
  have hpQ : p ∉ Rr ++ [zij] := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact H.hFd p hpF ⟨h, j, K.aHJ, hRr.2.1 p hm⟩
    · have : p = zij := by simpa using hm
      exact H.hFd p hpF ⟨i, j, K.aIJ, this ▸ hzijS⟩
  have hpzij : G.Adj p zij := by
    rw [hpq]
    exact (hT.u2 j K.aIJ K.hj.symm q (trav_qF hT) zij (head_mem hzij)).mpr ⟨rfl, hzij⟩
  have hlenQ : (Rr ++ [zij]).length = Rr.length + 1 := by simp
  have hadj : ∀ t (ht : t < (Rr ++ [zij]).length),
      (G.Adj p (Rr ++ [zij])[t] ↔ t = 0 ∨ t = (Rr ++ [zij]).length - 1) := by
    intro t ht
    rw [hlenQ] at ht ⊢
    by_cases htl : t < Rr.length
    · rw [List.getElem_append_left htl]
      have hmem : Rr[t] ∈ Rf h j := by rw [hRfhj]; exact List.getElem_mem htl
      rw [hT.u1 j K.aHJ K.ij.symm p hpF Rr[t] hmem, hRfhj]
      have hh0 : Rr.head? = some Rr[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      constructor
      · rintro ⟨-, hh⟩
        rw [hh0] at hh
        exact Or.inl (idx_inj hRr.1.2.1 (by omega) htl (Option.some_inj.mp hh)).symm
      · rintro (h0 | h0)
        · subst h0; exact ⟨rfl, hh0⟩
        · omega
    · have htl' : t = Rr.length := by omega
      subst htl'
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨fun _ => Or.inr (by omega), fun _ => hpzij⟩
  have hhole := hole_of_path' G p (Rr ++ [zij]) hQ (by rw [hlenQ]; omega) hpQ hadj
  have hev := H.hG.1 _ hhole
  rw [List.length_cons, hlenQ] at hev
  obtain ⟨m, hm⟩ := hev
  omega

theorem cross_core (H : Hyp G J S N F) {h i j k : W} (K : K4Set J G F S h i j k)
    {Rb : W → W → List V} (hRb : IsChoiceOfRungs J G S N Rb) {Rr : List V}
    (hRr : IsRung G S N h j Rr) (hlen : 2 ≤ Rr.length) : False := by
  have hS := H.hmax.1
  obtain ⟨Ra, hRa, hRahj, -⟩ := choice_update hS hRb K.aHJ hRr
  obtain ⟨c, d, p, q, P, hT⟩ := TA Ra hRa
  have hpos : 0 < Rr.length := by omega
  rcases trav_set hS K hRa hT with e | e
  · obtain ⟨_, _, _, hT'⟩ := trav_norm hT e
    refine core TA H K hRb hRr hlen (fun y hy hyX => ?_)
    have h1 := (trav_X_iff hRa hT' K.aHJ K.ij.symm (by rw [hRahj]; exact last_mem hy)).mp hyX
    rw [hRahj] at h1
    exact head_ne_last_of_len hRr.1.2.1 hlen h1 hy rfl
  · obtain ⟨_, _, _, hT'⟩ := trav_norm hT e
    have hrev : Ra j h = Rr.reverse := by rw [(hRa h j K.aHJ).2, hRahj]
    refine core TA H K.swap3 hRb (rung_reverse hS K.aHJ hRr) (by simpa using hlen)
      (fun y hy hyX => ?_)
    rw [List.getLast?_reverse] at hy
    have h1 := (trav_X_iff hRa hT' K.aHJ.symm K.hk
      (by rw [hrev]; exact List.mem_reverse.mpr (head_mem hy))).mp hyX
    rw [hrev, List.head?_reverse] at h1
    exact head_ne_last_of_len hRr.1.2.1 hlen hy h1 rfl

theorem k4_final (H : Hyp G J S N F) {h i j k : W} (K : K4Set J G F S h i j k)
    {Rb : W → W → List V} (hRb : IsChoiceOfRungs J G S N Rb) : False := by
  have hS := H.hmax.1
  have hsym : ∀ a b, J.Adj a b → S a b = S b a := fun a b h => hS.1 a b h
  obtain ⟨Rn, hRn, hnd⟩ := H.hK4 K.K4
  have two : ∀ {a b : W}, J.Adj a b → (Rn a b).length ≠ 1 → 2 ≤ (Rn a b).length := by
    intro a b hab hne
    have := List.length_pos_iff.mpr (hRn a b hab).1.1.1
    omega
  by_cases l1 : (Rn h j).length = 1
  · by_cases l2 : (Rn j i).length = 1
    · by_cases l3 : (Rn i k).length = 1
      · by_cases l4 : (Rn k h).length = 1
        · exact hnd (Or.inl ⟨K.K4, h, j, i, k, K.hj, K.hi, K.hk, K.ij.symm, K.jk, K.ik, l1, l2, l3, l4⟩)
        · have l4' : (Rn h k).length ≠ 1 := by
            rw [(hRn h k K.aHK).2, List.length_reverse] at l4
            exact l4
          exact cross_core TA H (K.swap2 hsym) hRb (hRn h k K.aHK).1 (two K.aHK l4')
      · exact cross_core TA H ((K.swap1 hsym).swap2 hsym) hRb (hRn i k K.aIK).1 (two K.aIK l3)
    · have l2' : (Rn i j).length ≠ 1 := by
        rw [(hRn i j K.aIJ).2, List.length_reverse] at l2; exact l2
      exact cross_core TA H (K.swap1 hsym) hRb (hRn i j K.aIJ).1 (two K.aIJ l2')
  · exact cross_core TA H K hRb (hRn h j K.aHJ).1 (two K.aHJ l1)

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem final {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (h3 : ∃ a b c d, J.Adj a b ∧ J.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (∃ x ∈ attachments G F (ssVerts J S), x ∈ S a b) ∧ (∃ x ∈ attachments G F (ssVerts J S), x ∈ S c d)) :
    False := by
  have H : Hyp G J S N F := ⟨hG, hJ, hmax, hnoE, hK4, happ, hFc, hFd, hsat, hmin⟩
  have hS := hmax.1
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, ⟨x, hxX, hxS⟩, ⟨x', hx'X, hx'S⟩⟩ := h3
  obtain ⟨Qx, hQx, hxQ⟩ := hS.2.2.2.1 a b hab x hxS
  obtain ⟨Qx', hQx', hx'Q⟩ := hS.2.2.2.1 c d hcd x' hx'S
  obtain ⟨Rs, hRs, -⟩ := hS.2.2.2.2.2.2
  have hne : s(c, d) ≠ s(a, b) := sym2_ne_left (Ne.symm hac) (Ne.symm hbc)
  obtain ⟨R0, hR0, hR0ab, hR0cd⟩ := two_update hS (Rb := Rs) (fun u v h => hRs u v h) hab hcd hne hQx hQx'
  have hB0 : Broad J G F S R0 := ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd,
    ⟨x, hxX, by rw [hR0ab]; exact hxQ⟩, ⟨x', hx'X, by rw [hR0cd]; exact hx'Q⟩⟩
  have hAB := all_broad H hR0 hB0
  have TA : ∀ R, IsChoiceOfRungs J G S N R → ∃ c d p q P, Trav J G F R c d p q P :=
    fun R hR => trav_exists H hR (hAB R hR)
  obtain ⟨i, j, p, q, P, hT⟩ := TA R0 hR0
  by_cases HA : ∀ R, IsChoiceOfRungs J G S N R → ∀ c d p' q' P', Trav J G F R c d p' q' P' →
      s(c, d) = s(i, j)
  · exact ext_contra H hR0 hT HA
  · push Not at HA
    obtain ⟨R1, hR1, e, f, p', q', P', hT1, hne1⟩ := HA
    have Mgen : ∀ {R R' : W → W → List V} {u v w1 w2 : W} {r s r' s' : V} {Q Q' : List V},
        IsChoiceOfRungs J G S N R → Trav J G F R u v r s Q →
        IsChoiceOfRungs J G S N R' → Trav J G F R' w1 w2 r' s' Q' →
        ∀ w, J.Adj u w → w ≠ v → u = w1 ∨ u = w2 ∨ w = w1 ∨ w = w2 := by
      intro R R' u v w1 w2 r s r' s' Q Q' hR hTa hR' hTb w huw hwv
      obtain ⟨y, hy⟩ := head_exists (hR u w huw).1.1.1
      exact opt H hR' hTb huw (trav_head_X hR hTa huw hwv hy) ((hR u w huw).1.2.1 y (head_mem hy))
    obtain ⟨hie, hif, hje, hjf, aie, aif, aje, ajf, hall, hK⟩ := combK4 hJ hT.adj hT1.adj
      (Ne.symm hne1) (Mgen hR0 hT hR1 hT1) (Mgen hR0 (trav_symm hT) hR1 hT1)
      (Mgen hR1 hT1 hR0 hT) (Mgen hR1 (trav_symm hT1) hR0 hT)
    have K : K4Set J G F S i j e f := by
      refine ⟨hT.adj.ne, hie, hif, hje, hjf, hT1.adj.ne, hT.adj, aie, aif, aje, ajf, hT1.adj, hall, hK,
        fun z hz hzX => ?_, fun z hz hzX => ?_⟩
      · rcases opt H hR1 hT1 hT.adj hzX hz with h | h | h | h
        · exact hie h
        · exact hif h
        · exact hje h
        · exact hjf h
      · rcases opt H hR0 hT hT1.adj hzX hz with h | h | h | h
        · exact hie h.symm
        · exact hje h.symm
        · exact hif h.symm
        · exact hjf h.symm
    exact k4_final TA H K hR0

end S58l
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S)))
    (h3 : ∃ a b c d, J.Adj a b ∧ J.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (∃ x ∈ attachments G F (ssVerts J S), x ∈ S a b) ∧ (∃ x ∈ attachments G F (ssVerts J S), x ∈ S c d)) : False :=
  S58l.final G hG J hJ S N hmax hnoE hK4 happ F hFc hFd hsat hmin h3
