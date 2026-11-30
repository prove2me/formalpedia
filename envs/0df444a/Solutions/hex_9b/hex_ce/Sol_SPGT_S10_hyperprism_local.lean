-- Prove2me | solution 1 for SPGT.S10.hyperprism_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:08:16.404484+00:00
-- url     : https://prove2.me/submissions/74db3049-7c07-4101-acb0-1e63c454585d

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_7a.hex_5e.Thm_SPGT_S10_lemma_10_3
import Theorems.hex_29.hex_87.Thm_SPGT_S10_lemma_10_5
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem head_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem last_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem ip_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), last_iff hnd hi, head_iff hnd' hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := ip_append (ip_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  ip_append h (ip_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_even {G : SimpleGraph V} (hG : IsBerge G) {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔
      (p.getLast? = some x ∧ q.head? = some y) ∨ (p.head? = some x ∧ q.getLast? = some y))
    (h4 : 4 ≤ p.length + q.length) : Even (p.length + q.length) := by
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ hp.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hq.1
  have h1 := SPGT.RR.IP_of_isInducedPath hp d
  have h2 := SPGT.RR.IP_of_isInducedPath hq d
  have hh := SPGT.RR.hole_of_append h1 h2 (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega)]
      intro he
      have hm : q[j] ∈ q := List.getElem_mem _
      rw [← he] at hm
      exact hd _ (List.getElem_mem _) hm)
    (by
      intro i j hi hj
      rw [SPGT.RR.getD_eq_getElem' d (by omega), SPGT.RR.getD_eq_getElem' d (by omega),
        hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff hp.2.1, head_iff hq.2.1,
        head_iff hp.2.1, last_iff hq.2.1]
      omega) (by omega)
  have := hh.even hG.1
  have e : p.length - 1 + (q.length - 1) + 2 = p.length + q.length := by omega
  rw [e] at this
  exact this
theorem mem_interior {l : List V} (hnd : l.Nodup) {v : V} :
    v ∈ l.tail.dropLast ↔ v ∈ l ∧ l.head? ≠ some v ∧ l.getLast? ≠ some v := by
  rcases l with _ | ⟨x, t⟩
  · simp
  · simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq, List.mem_cons]
    rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
    · subst ht; simp [eq_comm]
    · rw [List.concat_eq_append] at ht
      subst ht
      have hl : (x :: (m ++ [y])).getLast? = some y := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [hl]
      simp only [List.dropLast_concat, Option.some.injEq]
      rw [List.nodup_cons, List.nodup_append] at hnd
      simp only [List.mem_append, List.mem_singleton, not_or] at hnd
      constructor
      · intro hv
        refine ⟨Or.inr (List.mem_append_left _ hv), ?_, ?_⟩
        · rintro rfl; exact hnd.1.1 hv
        · rintro rfl; exact hnd.2.2.2 _ hv _ (by simp) rfl
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1.symm h2
        · rw [List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact h1
          · simp at h1; exact absurd h1.symm h3
theorem mem_split {l : List V} {v : V} (hv : v ∈ l) :
    l.head? = some v ∨ l.getLast? = some v ∨ v ∈ l.tail.dropLast := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · rcases List.mem_cons.mp hv with rfl | hv'
    · left; rfl
    · right
      rcases List.eq_nil_or_concat t with ht | ⟨m, y, ht⟩
      · subst ht; simp at hv'
      · rw [List.concat_eq_append] at ht
        subst ht
        rw [List.mem_append] at hv'
        rcases hv' with h | h
        · right; simpa using h
        · left; simp at h; subst h
          rw [← List.cons_append, List.getLast?_append]; simp
section HP
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
theorem hpS_mem {i : Fin 3} {v : V} : v ∈ hpS A C B i ↔ v ∈ A i ∨ v ∈ C i ∨ v ∈ B i := by
  simp [hpS, or_assoc]
theorem hpV_mem {v : V} : v ∈ hpV A C B ↔ ∃ i, v ∈ hpS A C B i := Iff.rfl
theorem rung_ip {a c b : Set V} {p : List V} (h : IsRung G a c b p) : IsInducedPath G p := h.1
theorem rung_head {a c b : Set V} {p : List V} (h : IsRung G a c b p) :
    ∃ x, p.head? = some x ∧ x ∈ a := h.2.1
theorem rung_last {a c b : Set V} {p : List V} (h : IsRung G a c b p) :
    ∃ y, p.getLast? = some y ∧ y ∈ b := h.2.2.1
theorem rung_mem (hH : IsHyperprism G A C B) {i : Fin 3} {p : List V}
    (h : IsRung G (A i) (C i) (B i) p) {v : V} (hv : v ∈ p) :
    (v ∈ A i ↔ p.head? = some v) ∧ (v ∈ B i ↔ p.getLast? = some v) ∧
      (v ∈ C i ↔ v ∈ p.tail.dropLast) ∧ v ∈ hpS A C B i := by
  obtain ⟨hAC, hAB, hCB⟩ := hH.2.1 i
  obtain ⟨x, hx, hxA⟩ := h.2.1
  obtain ⟨y, hy, hyB⟩ := h.2.2.1
  have hint := h.2.2.2
  have hnd := h.1.2.1
  have hcases := mem_split hv
  rw [hx, hy] at hcases ⊢
  have hvC : v ∈ p.tail.dropLast → v ∈ C i := hint v
  rw [mem_interior hnd, hx, hy]
  simp only [Option.some.injEq, ne_eq]
  rcases hcases with h1 | h1 | h1
  · simp only [Option.some.injEq] at h1
    subst h1
    refine ⟨by simp [hxA], ⟨fun hB => ?_, fun he => ?_⟩, ⟨fun hC => ?_, fun hh => ?_⟩, ?_⟩
    · exact absurd hB (Set.disjoint_left.mp hAB hxA)
    · subst he; exact absurd hyB (Set.disjoint_left.mp hAB hxA)
    · exact absurd hC (Set.disjoint_left.mp hAC hxA)
    · exact absurd rfl hh.2.1
    · exact hpS_mem.mpr (Or.inl hxA)
  · simp only [Option.some.injEq] at h1
    subst h1
    refine ⟨⟨fun hA => ?_, fun he => ?_⟩, by simp [hyB], ⟨fun hC => ?_, fun hh => ?_⟩, ?_⟩
    · exact absurd hyB (Set.disjoint_left.mp hAB hA)
    · subst he; exact absurd hyB (Set.disjoint_left.mp hAB hxA)
    · exact absurd hC (Set.disjoint_right.mp hCB hyB)
    · exact absurd rfl hh.2.2
    · exact hpS_mem.mpr (Or.inr (Or.inr hyB))
  · have hvC' := hvC h1
    rw [mem_interior hnd, hx, hy] at h1
    simp only [ne_eq, Option.some.injEq] at h1
    refine ⟨⟨fun hA => absurd hvC' (Set.disjoint_left.mp hAC hA), fun he => absurd he h1.2.1⟩,
      ⟨fun hB => absurd hB (Set.disjoint_left.mp hCB hvC'), fun he => absurd he h1.2.2⟩,
      ⟨fun _ => ⟨hv, h1.2.1, h1.2.2⟩, fun _ => hvC'⟩, hpS_mem.mpr (Or.inr (Or.inl hvC'))⟩
theorem rung_len (hH : IsHyperprism G A C B) {i : Fin 3} {p : List V}
    (h : IsRung G (A i) (C i) (B i) p) : 2 ≤ p.length := by
  obtain ⟨x, hx, hxA⟩ := h.2.1
  obtain ⟨y, hy, hyB⟩ := h.2.2.1
  have hxy : x ≠ y := fun e => Set.disjoint_left.mp (hH.2.1 i).2.1 hxA (e ▸ hyB)
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hx
  · simp at hx hy; exact absurd (hx.symm.trans hy) hxy
  · simp
theorem side_disj (hH : IsHyperprism G A C B) {i j : Fin 3} (hij : i ≠ j) {v : V}
    (hi : v ∈ hpS A C B i) : v ∉ hpS A C B j :=
  Set.disjoint_left.mp (hH.2.2.1 i j hij) hi
theorem rung_cross (hH : IsHyperprism G A C B) {i j : Fin 3} (hij : i ≠ j) {p q : List V}
    (hp : IsRung G (A i) (C i) (B i) p) (hq : IsRung G (A j) (C j) (B j) q) {x y : V}
    (hx : x ∈ p) (hy : y ∈ q) :
    G.Adj x y ↔ (p.head? = some x ∧ q.head? = some y) ∨ (p.getLast? = some x ∧ q.getLast? = some y) := by
  obtain ⟨hxA, hxB, -, hxS⟩ := rung_mem hH hp hx
  obtain ⟨hyA, hyB, -, hyS⟩ := rung_mem hH hq hy
  rw [hH.2.2.2.1 i j hij x hxS y hyS, hxA, hxB, hyA, hyB]
theorem rung_disj (hH : IsHyperprism G A C B) {i j : Fin 3} (hij : i ≠ j) {p q : List V}
    (hp : IsRung G (A i) (C i) (B i) p) (hq : IsRung G (A j) (C j) (B j) q) :
    ∀ x ∈ p, x ∉ q := fun x hx hx' =>
  side_disj hH hij (rung_mem hH hp hx).2.2.2 (rung_mem hH hq hx').2.2.2
theorem pair_even (hG : IsBerge G) (hH : IsHyperprism G A C B) {i j : Fin 3} (hij : i ≠ j)
    {p q : List V} (hp : IsRung G (A i) (C i) (B i) p) (hq : IsRung G (A j) (C j) (B j) q) :
    Even (p.length + q.length) := by
  have := hole_even hG hp.1 (ip_reverse hq.1) (by
      intro x hx hx'; exact rung_disj hH hij hp hq x hx (List.mem_reverse.mp hx'))
    (by
      intro x hx y hy
      rw [rung_cross hH hij hp hq hx (List.mem_reverse.mp hy), List.head?_reverse,
        List.getLast?_reverse]
      tauto)
    (by have := rung_len hH hp; have := rung_len hH hq; simp; omega)
  simpa using this
theorem exists_rung (hH : IsHyperprism G A C B) (i : Fin 3) {v : V} (hv : v ∈ hpS A C B i) :
    ∃ p, IsRung G (A i) (C i) (B i) p ∧ v ∈ p := hH.2.2.2.2.1 i v hv
theorem rungs_even (hG : IsBerge G) (hH : IsHyperprism G A C B) (i : Fin 3) (p : List V)
    (hp : IsRung G (A i) (C i) (B i) p) : Even (p.length - 1) := by
  obtain ⟨r0, hr0, hev⟩ := hH.2.2.2.2.2
  have h0 := rung_len hH hr0
  have odd_of : ∀ j, j ≠ 0 → ∀ q, IsRung G (A j) (C j) (B j) q → Odd q.length := by
    intro j hj q hq
    have := pair_even hG hH hj hq hr0
    have hq2 := rung_len hH hq
    obtain ⟨k, hk⟩ := hev
    obtain ⟨m, hm⟩ := this
    exact ⟨q.length / 2, by omega⟩
  have hodd : Odd p.length := by
    by_cases hi : i = 0
    · subst hi
      obtain ⟨w, hw⟩ := (hH.1 1).1
      obtain ⟨q, hq, -⟩ := exists_rung hH 1 (hpS_mem.mpr (Or.inl hw))
      have h1 := odd_of 1 (by decide) q hq
      have := pair_even hG hH (show (0 : Fin 3) ≠ 1 by decide) hp hq
      obtain ⟨k, hk⟩ := h1
      obtain ⟨m, hm⟩ := this
      exact ⟨p.length / 2, by omega⟩
    · exact odd_of i hi p hp
  have := rung_len hH hp
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩
theorem rung_prism (hH : IsHyperprism G A C B) (r : Fin 3 → List V)
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i)) : IsPrism G r := by
  refine ⟨fun i => ⟨(hr i).1, rung_len hH (hr i)⟩, fun i j hij => rung_disj hH hij (hr i) (hr j),
    fun i j hij x hx y hy => rung_cross hH hij (hr i) (hr j) hx hy⟩
end HP
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
section Sym
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
theorem rung_rev {a c b : Set V} {p : List V} (h : IsRung G a c b p) :
    IsRung G b c a p.reverse := by
  refine ⟨ip_reverse h.1, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hyB⟩ := h.2.2.1
    exact ⟨y, by rw [List.head?_reverse]; exact hy, hyB⟩
  · obtain ⟨x, hx, hxA⟩ := h.2.1
    exact ⟨x, by rw [List.getLast?_reverse]; exact hx, hxA⟩
  · intro v hv
    rw [mem_interior (List.nodup_reverse.mpr h.1.2.1), List.head?_reverse, List.getLast?_reverse,
      List.mem_reverse] at hv
    exact h.2.2.2 v ((mem_interior h.1.2.1).mpr ⟨hv.1, hv.2.2, hv.2.1⟩)
theorem rung_mono {a c b a' c' b' : Set V} (ha : a ⊆ a') (hc : c ⊆ c') (hb : b ⊆ b')
    {p : List V} (h : IsRung G a c b p) : IsRung G a' c' b' p := by
  obtain ⟨h1, ⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩, h4⟩ := h
  exact ⟨h1, ⟨x, hx, ha hxa⟩, ⟨y, hy, hb hyb⟩, fun v hv => hc (h4 v hv)⟩
theorem hpS_swap (i : Fin 3) : hpS B C A i = hpS A C B i := by
  ext v; simp only [hpS_mem]; tauto
theorem hpV_swap : hpV B C A = hpV A C B := by
  ext v; simp only [hpV_mem, hpS_swap]
theorem local_swap (X : Set V) : HLocal B C A X ↔ HLocal A C B X := by
  unfold HLocal
  simp only [hpS_swap]
  tauto
theorem swap_hp (hH : IsHyperprism G A C B) : IsHyperprism G B C A := by
  refine ⟨fun i => ⟨(hH.1 i).2.2, (hH.1 i).2.1, (hH.1 i).1⟩,
    fun i => ⟨(hH.2.1 i).2.2.symm, (hH.2.1 i).2.1.symm, (hH.2.1 i).1.symm⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij; rw [hpS_swap (A := A) (C := C) (B := B) i, hpS_swap (A := A) (C := C) (B := B) j]; exact hH.2.2.1 i j hij
  · intro i j hij x hx y hy
    rw [hpS_swap] at hx hy
    rw [hH.2.2.2.1 i j hij x hx y hy]; tauto
  · intro i v hv
    rw [hpS_swap] at hv
    obtain ⟨p, hp, hvp⟩ := hH.2.2.2.2.1 i v hv
    exact ⟨p.reverse, rung_rev hp, List.mem_reverse.mpr hvp⟩
  · obtain ⟨p, hp, hev⟩ := hH.2.2.2.2.2
    exact ⟨p.reverse, rung_rev hp, by simpa using hev⟩
theorem hpV_perm (σ : Equiv.Perm (Fin 3)) :
    hpV (fun i => A (σ i)) (fun i => C (σ i)) (fun i => B (σ i)) = hpV A C B := by
  ext v
  constructor
  · rintro ⟨i, h⟩; exact ⟨σ i, h⟩
  · rintro ⟨j, h⟩
    refine ⟨σ.symm j, ?_⟩
    show v ∈ hpS A C B (σ (σ.symm j))
    rw [Equiv.apply_symm_apply]; exact h
theorem unionPerm (D : Fin 3 → Set V) (σ : Equiv.Perm (Fin 3)) :
    {v | ∃ i, v ∈ D (σ i)} = {v | ∃ i, v ∈ D i} := by
  ext v
  constructor
  · rintro ⟨i, h⟩; exact ⟨σ i, h⟩
  · rintro ⟨j, h⟩
    refine ⟨σ.symm j, ?_⟩
    simp only [Equiv.apply_symm_apply]; exact h
theorem local_perm (σ : Equiv.Perm (Fin 3)) (X : Set V) :
    HLocal (fun i => A (σ i)) (fun i => C (σ i)) (fun i => B (σ i)) X ↔ HLocal A C B X := by
  unfold HLocal
  rw [unionPerm A σ, unionPerm B σ]
  constructor
  · rintro (⟨i, h⟩ | h | h)
    · exact Or.inl ⟨σ i, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨j, h⟩ | h | h)
    · refine Or.inl ⟨σ.symm j, ?_⟩
      show X ⊆ hpS A C B (σ (σ.symm j))
      rw [Equiv.apply_symm_apply]; exact h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
theorem perm_hp (hG : IsBerge G) (hH : IsHyperprism G A C B) (σ : Equiv.Perm (Fin 3)) :
    IsHyperprism G (fun i => A (σ i)) (fun i => C (σ i)) (fun i => B (σ i)) := by
  refine ⟨fun i => hH.1 (σ i), fun i => hH.2.1 (σ i),
    fun i j hij => hH.2.2.1 (σ i) (σ j) (σ.injective.ne hij),
    fun i j hij => hH.2.2.2.1 (σ i) (σ j) (σ.injective.ne hij),
    fun i => hH.2.2.2.2.1 (σ i), ?_⟩
  obtain ⟨w, hw⟩ := (hH.1 (σ 0)).1
  obtain ⟨p, hp, -⟩ := exists_rung hH (σ 0) (hpS_mem.mpr (Or.inl hw))
  exact ⟨p, hp, rungs_even hG hH _ p hp⟩
end Sym
structure Ctx [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A C B : Fin 3 → Set V)
    (F : Set V) : Prop where
  berge : IsBerge G
  nk4 : ¬ AppearsK4Nondegenerate G
  nbsp : ¬ AdmitsBalancedSkewPartition G
  hp : IsHyperprism G A C B
  max : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
    hpV A' C' B' ⊆ hpV A C B
  conn : IsConnectedSet G F
  disj : ∀ v ∈ F, v ∉ hpV A C B
  nonloc : ¬ HLocal A C B (attach G (hpV A C B) F)
  min : ∀ F' ⊆ F, IsConnectedSet G F' → ¬ HLocal A C B (attach G (hpV A C B) F') → F' = F
section CtxSym
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
theorem Ctx.swap (h : Ctx G A C B F) : Ctx G B C A F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, swap_hp h4, ?_, h6, ?_, ?_, ?_⟩
  · rw [hpV_swap]; exact h5
  · rw [hpV_swap]; exact h7
  · rw [hpV_swap, local_swap]; exact h8
  · rw [hpV_swap]; intro F' h h' h''; rw [local_swap] at h''; exact h9 F' h h' h''
theorem Ctx.perm (h : Ctx G A C B F) (σ : Equiv.Perm (Fin 3)) :
    Ctx G (fun i => A (σ i)) (fun i => C (σ i)) (fun i => B (σ i)) F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, perm_hp h1 h4 σ, ?_, h6, ?_, ?_, ?_⟩
  · rw [hpV_perm]; exact h5
  · rw [hpV_perm]; exact h7
  · rw [hpV_perm, local_perm]; exact h8
  · rw [hpV_perm]; intro F' h h' h''; rw [local_perm] at h''; exact h9 F' h h' h''
end CtxSym
theorem conn_of_ip {G : SimpleGraph V} {f : List V} (hf : IsInducedPath G f) :
    IsConnectedSet G {v | v ∈ f} := by
  have hpos : 0 < f.length := List.length_pos_iff.mpr hf.1
  have hstep : ∀ i (hi : i < f.length),
      (G.induce {v | v ∈ f}).Reachable ⟨f[0], List.getElem_mem _⟩ ⟨f[i], List.getElem_mem _⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj f[k] f[k + 1]
      have := (hf.2.2 ⟨k, by omega⟩ ⟨k + 1, hi⟩).mpr (Or.inl rfl)
      simpa using this
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (hstep i hi).symm.trans (hstep j hj)
section Loc
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
theorem hloc_mono {X Y : Set V} (hXY : X ⊆ Y) (h : HLocal A C B Y) : HLocal A C B X := by
  rcases h with ⟨i, h⟩ | h | h
  · exact Or.inl ⟨i, hXY.trans h⟩
  · exact Or.inr (Or.inl (hXY.trans h))
  · exact Or.inr (Or.inr (hXY.trans h))
theorem A_side (hH : IsHyperprism G A C B) {i j : Fin 3} {v : V} (hv : v ∈ hpS A C B i)
    (hj : v ∈ A j) : j = i := by
  by_contra hne
  exact side_disj hH hne (hpS_mem.mpr (Or.inl hj)) hv
theorem B_side (hH : IsHyperprism G A C B) {i j : Fin 3} {v : V} (hv : v ∈ hpS A C B i)
    (hj : v ∈ B j) : j = i := by
  by_contra hne
  exact side_disj hH hne (hpS_mem.mpr (Or.inr (Or.inr hj))) hv
theorem nl_pair (hH : IsHyperprism G A C B) {i j : Fin 3} (hij : i ≠ j) {x y : V}
    (hx : x ∈ hpS A C B i) (hy : y ∈ hpS A C B j) (hA : ¬ (x ∈ A i ∧ y ∈ A j))
    (hB : ¬ (x ∈ B i ∧ y ∈ B j)) {X : Set V} (hxX : x ∈ X) (hyX : y ∈ X) :
    ¬ HLocal A C B X := by
  rintro (⟨k, h⟩ | h | h)
  · have h1 := h hxX
    have h2 := h hyX
    by_cases hk : k = i
    · subst hk; exact side_disj hH hij h2 hy
    · exact side_disj hH hk h1 hx
  · obtain ⟨k, hk⟩ := h hxX
    obtain ⟨l, hl⟩ := h hyX
    have := A_side hH hx hk
    have := A_side hH hy hl
    subst_vars
    exact hA ⟨hk, hl⟩
  · obtain ⟨k, hk⟩ := h hxX
    obtain ⟨l, hl⟩ := h hyX
    have := B_side hH hx hk
    have := B_side hH hy hl
    subst_vars
    exact hB ⟨hk, hl⟩
end Loc
theorem mem_seg {f : List V} {lo k : ℕ} {x : V} (hx : x ∈ (f.drop lo).take k) :
    ∃ t, t < k ∧ ∃ h : lo + t < f.length, x = f[lo + t] := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take, List.length_drop] at ht
  exact ⟨t, by omega, by omega, by simp [List.getElem_take, List.getElem_drop]⟩
theorem mem_seg' {f : List V} {lo k t : ℕ} (ht : t < k) (h : lo + t < f.length) :
    f[lo + t] ∈ (f.drop lo).take k := by
  rw [List.mem_iff_getElem]
  exact ⟨t, by simp; omega, by simp [List.getElem_take, List.getElem_drop]⟩
section Seg
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
theorem seg_full (hc : Ctx G A C B F) {f : List V} (hf : IsInducedPath G f)
    (hfF : ∀ v, v ∈ f ↔ v ∈ F) {v1 v2 : V} (hv1 : v1 ∈ hpV A C B) (hv2 : v2 ∈ hpV A C B)
    (hnl : ¬ HLocal A C B {v1, v2}) {m s : ℕ} (hm : m < f.length) (hs : s < f.length)
    (h1 : G.Adj f[m] v1) (h2 : G.Adj f[s] v2) :
    min m s = 0 ∧ max m s + 1 = f.length := by
  set lo := min m s
  set hi := max m s
  have hlo : lo ≤ hi := min_le_max
  have hhi : hi < f.length := max_lt hm hs
  set g := (f.drop lo).take (hi - lo + 1) with hg
  have hgip : IsInducedPath G g := ip_take (ip_drop hf (by omega)) (by omega)
  have hgF : {v | v ∈ g} ⊆ F := by
    intro x hx
    obtain ⟨t, -, h, rfl⟩ := mem_seg hx
    exact (hfF _).mp (List.getElem_mem _)
  have hmg : f[m] ∈ g := by
    have := mem_seg' (f := f) (lo := lo) (k := hi - lo + 1) (t := m - lo)
      (by have := min_le_left m s; have := le_max_left m s; omega) (by omega)
    have e : lo + (m - lo) = m := by have := min_le_left m s; omega
    simp only [e] at this
    exact this
  have hsg : f[s] ∈ g := by
    have := mem_seg' (f := f) (lo := lo) (k := hi - lo + 1) (t := s - lo)
      (by have := min_le_right m s; have := le_max_right m s; omega) (by omega)
    have e : lo + (s - lo) = s := by have := min_le_right m s; omega
    simp only [e] at this
    exact this
  have hnl' : ¬ HLocal A C B (attach G (hpV A C B) {v | v ∈ g}) := by
    intro hl
    apply hnl
    refine hloc_mono ?_ hl
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨hv1, f[m], hmg, h1⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨hv2, f[s], hsg, h2⟩
  have heq := hc.min _ hgF (conn_of_ip hgip) hnl'
  have hpos : 0 < f.length := by omega
  have h0 : f[0] ∈ g := by
    have : f[0] ∈ F := (hfF _).mp (List.getElem_mem _)
    rw [← heq] at this; exact this
  have hl : f[f.length - 1] ∈ g := by
    have : f[f.length - 1] ∈ F := (hfF _).mp (List.getElem_mem _)
    rw [← heq] at this; exact this
  obtain ⟨t, ht, h', e⟩ := mem_seg h0
  obtain ⟨t', ht', h'', e'⟩ := mem_seg hl
  have i1 := (hf.2.1.getElem_inj_iff).mp e
  have i2 := (hf.2.1.getElem_inj_iff).mp e'
  omega
end Seg
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
theorem disj4 {X X' Y Y' : Set V} (h1 : Disjoint X Y) (h2 : Disjoint X Y') (h3 : Disjoint X' Y)
    (h4 : Disjoint X' Y') : Disjoint (X ∪ X') (Y ∪ Y') :=
  Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨h1, h2⟩,
    Set.disjoint_union_right.mpr ⟨h3, h4⟩⟩
section Ext
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
def upd (D : Fin 3 → Set V) (k : Fin 3) (X : Set V) : Fin 3 → Set V :=
  fun i => if i = k then D k ∪ X else D i
theorem upd_self (D : Fin 3 → Set V) (k : Fin 3) (X : Set V) : upd D k X k = D k ∪ X := by
  simp [upd]
theorem upd_ne (D : Fin 3 → Set V) {k i : Fin 3} (X : Set V) (h : i ≠ k) : upd D k X i = D i := by
  simp [upd, h]
theorem hpS_upd_self (k : Fin 3) (Au Cu Bu : Set V) {v : V} :
    v ∈ hpS (upd A k Au) (upd C k Cu) (upd B k Bu) k ↔
      v ∈ hpS A C B k ∨ v ∈ Au ∨ v ∈ Cu ∨ v ∈ Bu := by
  simp only [hpS_mem, upd_self, Set.mem_union]; tauto
theorem hpS_upd_ne {k i : Fin 3} (h : i ≠ k) (Au Cu Bu : Set V) :
    hpS (upd A k Au) (upd C k Cu) (upd B k Bu) i = hpS A C B i := by
  simp only [hpS, upd_ne _ _ h]
theorem extendK (hH : IsHyperprism G A C B)
    (hmax : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
      hpV A' C' B' ⊆ hpV A C B) (k : Fin 3) (Au Cu Bu : Set V)
    (hN : ∀ w, w ∈ Au ∨ w ∈ Cu ∨ w ∈ Bu → w ∉ hpV A C B)
    (dAC : Disjoint Au Cu) (dAB : Disjoint Au Bu) (dCB : Disjoint Cu Bu)
    (hne : ∃ w, w ∈ Au ∨ w ∈ Cu ∨ w ∈ Bu)
    (hadj : ∀ w, w ∈ Au ∨ w ∈ Cu ∨ w ∈ Bu → ∀ l, l ≠ k → ∀ v ∈ hpS A C B l,
      (G.Adj w v ↔ (w ∈ Au ∧ v ∈ A l) ∨ (w ∈ Bu ∧ v ∈ B l)))
    (hrung : ∀ w, w ∈ Au ∨ w ∈ Cu ∨ w ∈ Bu →
      ∃ q, IsRung G (A k ∪ Au) (C k ∪ Cu) (B k ∪ Bu) q ∧ w ∈ q) : False := by
  have hnot : ∀ {w : V} {X : Set V} {i : Fin 3}, w ∈ hpS A C B i →
      (X = Au ∨ X = Cu ∨ X = Bu) → w ∉ X := by
    intro w X i hw hX hwX
    apply hN w (by rcases hX with rfl | rfl | rfl <;> tauto)
    exact ⟨i, hw⟩
  set A' := upd A k Au
  set C' := upd C k Cu
  set B' := upd B k Bu
  have hH' : IsHyperprism G A' C' B' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hik : i = k
      · subst hik
        simp only [A', C', B', upd_self]
        exact ⟨(hH.1 i).1.mono Set.subset_union_left, (hH.1 i).2.1.mono Set.subset_union_left,
          (hH.1 i).2.2.mono Set.subset_union_left⟩
      · simp only [A', C', B', upd_ne _ _ hik]; exact hH.1 i
    · intro i
      by_cases hik : i = k
      · subst hik
        simp only [A', C', B', upd_self]
        obtain ⟨h1, h2, h3⟩ := hH.2.1 i
        have dX : ∀ {X Y : Set V}, (X = Au ∨ X = Cu ∨ X = Bu) → (Y = A i ∨ Y = C i ∨ Y = B i) →
            Disjoint X Y := by
          intro X Y hX hY
          rw [Set.disjoint_left]
          intro x hx hy
          exact hnot (i := i) (hpS_mem.mpr (by rcases hY with rfl | rfl | rfl <;> tauto)) hX hx
        refine ⟨disj4 h1 (dX (Or.inr (Or.inl rfl)) (Or.inl rfl)).symm
            (dX (Or.inl rfl) (Or.inr (Or.inl rfl))) dAC,
          disj4 h2 (dX (Or.inr (Or.inr rfl)) (Or.inl rfl)).symm
            (dX (Or.inl rfl) (Or.inr (Or.inr rfl))) dAB,
          disj4 h3 (dX (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))).symm
            (dX (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))) dCB⟩
      · simp only [A', C', B', upd_ne _ _ hik]; exact hH.2.1 i
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hvi hvj
      by_cases hik : i = k
      · subst hik
        rw [hpS_upd_ne (Ne.symm hij)] at hvj
        rcases (hpS_upd_self i Au Cu Bu).mp hvi with h | h
        · exact side_disj hH hij h hvj
        · exact hN v h ⟨j, hvj⟩
      · rw [hpS_upd_ne hik] at hvi
        by_cases hjk : j = k
        · subst hjk
          rcases (hpS_upd_self j Au Cu Bu).mp hvj with h | h
          · exact side_disj hH hij hvi h
          · exact hN v h ⟨i, hvi⟩
        · rw [hpS_upd_ne hjk] at hvj
          exact side_disj hH hij hvi hvj
    · 
      have key : ∀ x y : V, x ∈ hpS A' C' B' k → ∀ l, l ≠ k → y ∈ hpS A C B l →
          (G.Adj x y ↔ (x ∈ A' k ∧ y ∈ A' l) ∨ (x ∈ B' k ∧ y ∈ B' l)) := by
        intro x y hx l hl hy
        simp only [A', B', upd_self, upd_ne _ _ hl, Set.mem_union]
        rcases (hpS_upd_self k Au Cu Bu).mp hx with h | h
        · rw [hH.2.2.2.1 k l (Ne.symm hl) x h y hy]
          have h1 : x ∉ Au := hnot h (Or.inl rfl)
          have h2 : x ∉ Bu := hnot h (Or.inr (Or.inr rfl))
          tauto
        · rw [hadj x h l hl y hy]
          have h1 : x ∉ A k := fun hA => hN x h ⟨k, hpS_mem.mpr (Or.inl hA)⟩
          have h2 : x ∉ B k := fun hB => hN x h ⟨k, hpS_mem.mpr (Or.inr (Or.inr hB))⟩
          tauto
      intro i j hij x hx y hy
      by_cases hik : i = k
      · subst hik
        rw [hpS_upd_ne (Ne.symm hij)] at hy
        exact key x y hx j (Ne.symm hij) hy
      · by_cases hjk : j = k
        · subst hjk
          rw [hpS_upd_ne hik] at hx
          rw [G.adj_comm, key y x hy i hik hx]
          tauto
        · rw [hpS_upd_ne hik] at hx
          rw [hpS_upd_ne hjk] at hy
          simp only [A', B', upd_ne _ _ hik, upd_ne _ _ hjk]
          exact hH.2.2.2.1 i j hij x hx y hy
    · intro i v hv
      by_cases hik : i = k
      · subst hik
        simp only [A', C', B', upd_self]
        rcases (hpS_upd_self i Au Cu Bu).mp hv with h | h
        · obtain ⟨p, hp, hvp⟩ := hH.2.2.2.2.1 i v h
          exact ⟨p, rung_mono Set.subset_union_left Set.subset_union_left
            Set.subset_union_left hp, hvp⟩
        · exact hrung v h
      · rw [hpS_upd_ne hik] at hv
        simp only [A', C', B', upd_ne _ _ hik]
        exact hH.2.2.2.2.1 i v hv
    · obtain ⟨p, hp, hev⟩ := hH.2.2.2.2.2
      refine ⟨p, ?_, hev⟩
      by_cases h0 : (0 : Fin 3) = k
      · simp only [A', C', B', upd, h0, if_true]
        rw [← h0]
        exact rung_mono Set.subset_union_left Set.subset_union_left Set.subset_union_left hp
      · simp only [A', C', B', upd_ne _ _ h0]; exact hp
  have hsub : hpV A C B ⊆ hpV A' C' B' := by
    rintro v ⟨i, hv⟩
    by_cases hik : i = k
    · subst hik; exact ⟨i, (hpS_upd_self i Au Cu Bu).mpr (Or.inl hv)⟩
    · exact ⟨i, by rw [hpS_upd_ne hik]; exact hv⟩
  obtain ⟨w, hw⟩ := hne
  have := hmax A' C' B' hH' hsub ⟨k, (hpS_upd_self k Au Cu Bu).mpr (Or.inr hw)⟩
  exact hN w hw this
end Ext
theorem attach_suffix {G : SimpleGraph V} {f r : List V} (hf : IsInducedPath G f)
    (hr : IsInducedPath G r) (hd : ∀ x ∈ f, x ∉ r) {z : V} (hz : f.getLast? = some z)
    (hex : ∃ k ∈ r, r.head? ≠ some k ∧ G.Adj z k)
    (honly : ∀ x ∈ f, ∀ k ∈ r, r.head? ≠ some k → G.Adj x k → x = z) :
    ∃ t, 0 < t ∧ t < r.length ∧ IsInducedPath G (f ++ r.drop t) ∧
      (∀ y ∈ r.drop t, r.head? ≠ some y) ∧ (r.drop t).getLast? = r.getLast? := by
  classical
  obtain ⟨k, hk, hk0, hzk⟩ := hex
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hk
  have hs0 : s ≠ 0 := by
    rintro rfl; exact hk0 (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hs])
  obtain ⟨t, h1, h2, ht, hmax⟩ := SPGT.RR.exists_max (P := fun t => ∃ h : t < r.length,
    G.Adj z r[t]) (i := s) (j := r.length - 1) ⟨s, le_rfl, by omega, hs, hzk⟩
  obtain ⟨htl, hzt⟩ := ht
  have hnd := hr.2.1
  have hne0 : ∀ y ∈ r.drop t, r.head? ≠ some y := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
    simp only [List.getElem_drop]
    rw [Ne, head_iff hnd]
    omega
  refine ⟨t, by omega, htl, ?_, hne0, ?_⟩
  · refine ip_append hf (ip_drop hr htl) (fun x hx hx' => hd x hx (List.mem_of_mem_drop hx')) ?_
    intro x hx y hy
    have hyr := List.mem_of_mem_drop hy
    constructor
    · intro hxy
      have hxz := honly x hx y hyr (hne0 y hy) hxy
      subst hxz
      refine ⟨hz, ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      simp only [List.getElem_drop] at hxy ⊢
      rw [List.head?_drop, List.getElem?_eq_getElem htl]
      simp only [List.length_drop] at hm
      by_contra hne
      have hm0 : m ≠ 0 := by rintro rfl; exact hne rfl
      exact hmax (t + m) (by omega) (by omega) ⟨by omega, hxy⟩
    · rintro ⟨h1, h2⟩
      rw [hz] at h1
      cases Option.some_inj.mp h1
      rw [List.head?_drop, List.getElem?_eq_getElem htl] at h2
      cases Option.some_inj.mp h2
      exact hzt
  · rw [List.getLast?_drop]
    simp [show ¬ (r.length ≤ t) by omega]
section Run
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
theorem pverts_side (hH : IsHyperprism G A C B) {r : Fin 3 → List V}
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i)) {v : V} (hv : v ∈ pverts r) :
    v ∈ hpV A C B := by
  obtain ⟨i, hi⟩ := hv
  exact ⟨i, (rung_mem hH (hr i) hi).2.2.2⟩
theorem run103 (hc : Ctx G A C B F) {r : Fin 3 → List V}
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i)) {a b : Fin 3 → V}
    (ha : ∀ i, (r i).head? = some (a i)) (hb : ∀ i, (r i).getLast? = some (b i))
    {x1 : V} (hx1r : x1 ∈ r 0) (hx1C : x1 ∈ C 0) (hx1 : ∃ w ∈ F, G.Adj w x1)
    {x2 : V} (hx2r : x2 ∈ r 1 ∨ x2 ∈ r 2) (hx2 : ∃ w ∈ F, G.Adj w x2) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out4At G r a 0 f ∨ Out4At G (revP r) b 0 f) := by
  have hH := hc.hp
  have hR := rung_prism hH r hr
  have heven : ∀ i, Even ((r i).length - 1) := fun i => rungs_even hc.berge hH i _ (hr i)
  have hmaj : ∀ v ∈ F, ¬ IsMajor G a b v := fun v _ hv =>
    hc.nbsp (lemma_10_5 G hc.berge r a b hR ha hb hc.nk4 heven v hv)
  have hFK : ∀ v ∈ F, v ∉ pverts r := fun v hv hv' => hc.disj v hv (pverts_side hH hr hv')
  have hx1m := rung_mem hH (hr 0) hx1r
  have hx1a : x1 ≠ a 0 := by
    intro e
    have : x1 ∈ A 0 := hx1m.1.mpr (by rw [e]; exact ha 0)
    exact Set.disjoint_left.mp (hH.2.1 0).1 this hx1C
  have hx1b : x1 ≠ b 0 := by
    intro e
    have : x1 ∈ B 0 := hx1m.2.1.mpr (by rw [e]; exact hb 0)
    exact Set.disjoint_left.mp (hH.2.1 0).2.2 hx1C this
  have hx2n : x2 ∉ r 0 := by
    intro h
    rcases hx2r with h' | h'
    · exact rung_disj hH (by decide : (0 : Fin 3) ≠ 1) (hr 0) (hr 1) x2 h h'
    · exact rung_disj hH (by decide : (0 : Fin 3) ≠ 2) (hr 0) (hr 2) x2 h h'
  have hx2p : x2 ∈ pverts r := by
    rcases hx2r with h' | h'
    · exact ⟨1, h'⟩
    · exact ⟨2, h'⟩
  obtain ⟨w1, hw1, hw1x⟩ := hx1
  obtain ⟨w2, hw2, hw2x⟩ := hx2
  exact lemma_10_3 G hc.berge r a b hR ha hb hc.nk4 F hFK hc.conn hmaj 0 x1
    ⟨⟨0, hx1r⟩, w1, hw1, hw1x⟩ hx1r hx1a hx1b x2 ⟨hx2p, w2, hw2, hw2x⟩ hx2n
end Run
section Out4
variable {G : SimpleGraph V} {A C B : Fin 3 → Set V}
theorem fin3_ne0 {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) (l : Fin 3) (hl : l ≠ 0) :
    i = l ∨ j = l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
theorem out4_facts (hH : IsHyperprism G A C B) {r : Fin 3 → List V}
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i)) {a : Fin 3 → V}
    (ha : ∀ i, (r i).head? = some (a i)) {f : List V} (h : Out4At G r a 0 f) :
    (∀ x, f.head? = some x → ∀ l : Fin 3, l ≠ 0 → G.Adj x (a l)) ∧
    (∃ z k, f.getLast? = some z ∧ k ∈ r 0 ∧ k ≠ a 0 ∧ G.Adj z k) ∧
    (∀ v ∈ f, ∀ l : Fin 3, l ≠ 0 → ∀ k ∈ r l, G.Adj v k → f.head? = some v ∧ k = a l) ∧
    (∀ v ∈ f, ∀ k ∈ r 0, k ≠ a 0 → G.Adj v k → f.getLast? = some v) := by
  obtain ⟨i, j, hij, hi0, hj0, hhead, hlast, hedge⟩ := h
  have ham : ∀ l, a l ∈ r l := fun l => List.mem_of_mem_head? (ha l)
  refine ⟨?_, hlast, ?_, ?_⟩
  · intro x hx l hl
    rcases fin3_ne0 hij hi0 hj0 l hl with rfl | rfl
    · exact (hhead x hx).1
    · exact (hhead x hx).2
  · intro v hv l hl k hk hvk
    have hka : k ≠ a 0 := fun e => rung_disj hH hl (hr l) (hr 0) k hk (e ▸ ham 0)
    rcases hedge v hv k ⟨l, hk⟩ hka hvk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1, ?_⟩
      rcases h2 with rfl | rfl
      · by_cases hil : i = l
        · subst hil; rfl
        · exact absurd hk (rung_disj hH hil (hr i) (hr l) _ (ham i))
      · by_cases hjl : j = l
        · subst hjl; rfl
        · exact absurd hk (rung_disj hH hjl (hr j) (hr l) _ (ham j))
    · exact absurd h2 (rung_disj hH hl (hr l) (hr 0) k hk)
  · intro v hv k hk hka hvk
    rcases hedge v hv k ⟨0, hk⟩ hka hvk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h2 with rfl | rfl
      · exact absurd hk (rung_disj hH hi0 (hr i) (hr 0) _ (ham i))
      · exact absurd hk (rung_disj hH hj0 (hr j) (hr 0) _ (ham j))
    · exact h1
end Out4
section Fill
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
theorem fill (hc : Ctx G A C B F) {f : List V} (hf : IsInducedPath G f) (hfF : ∀ v ∈ f, v ∈ F)
    {x y : V} (hx : x ∈ hpV A C B) (hy : y ∈ hpV A C B) (hxf : ∃ w ∈ f, G.Adj w x)
    (hyf : ∃ w ∈ f, G.Adj w y) (hnl : ¬ HLocal A C B {x, y}) : ∀ v, v ∈ f ↔ v ∈ F := by
  have hsub : {v | v ∈ f} ⊆ F := fun v hv => hfF v hv
  have hnl' : ¬ HLocal A C B (attach G (hpV A C B) {v | v ∈ f}) := by
    intro hl
    apply hnl
    refine hloc_mono ?_ hl
    intro z hz
    rcases hz with rfl | hz
    · obtain ⟨w, hw, hwx⟩ := hxf; exact ⟨hx, w, hw, hwx⟩
    · rw [Set.mem_singleton_iff] at hz; subst hz
      obtain ⟨w, hw, hwy⟩ := hyf; exact ⟨hy, w, hw, hwy⟩
  have heq := hc.min _ hsub (conn_of_ip hf) hnl'
  intro v
  constructor
  · exact hfF v
  · intro hv; rw [← heq] at hv; exact hv
end Fill
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
theorem head_append {l l' : List V} {x : V} (h : l.head? = some x) : (l ++ l').head? = some x := by
  rcases l with _ | ⟨y, t⟩
  · simp at h
  · simpa using h
theorem last_append {l l' : List V} {x : V} (h : l'.getLast? = some x) :
    (l ++ l').getLast? = some x := by
  rw [List.getLast?_append, h]; rfl
theorem exists_head {l : List V} (h : l ≠ []) : ∃ x, l.head? = some x := by
  rcases l with _ | ⟨y, t⟩
  · exact absurd rfl h
  · exact ⟨y, rfl⟩
theorem exists_last {l : List V} (h : l ≠ []) : ∃ x, l.getLast? = some x :=
  ⟨l.getLast h, List.getLast?_eq_some_getLast h⟩
theorem fin3_12 (l : Fin 3) (hl : l ≠ 0) : l = 1 ∨ l = 2 := by
  fin_cases l <;> simp_all
section CaseC
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
theorem revP_rungs (hH : IsHyperprism G A C B) {r : Fin 3 → List V}
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i)) :
    ∀ i, IsRung G (B i) (C i) (A i) (revP r i) := fun i => rung_rev (hr i)
theorem revP_head {r : Fin 3 → List V} {b : Fin 3 → V}
    (hb : ∀ i, (r i).getLast? = some (b i)) : ∀ i, (revP r i).head? = some (b i) := by
  intro i; simp only [revP, List.head?_reverse]; exact hb i
theorem caseC_pre (hc : Ctx G A C B F) {r : Fin 3 → List V}
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i))
    {x1 : V} (hx1r : x1 ∈ r 0) (hx1C : x1 ∈ C 0) (hx1 : ∃ w ∈ F, G.Adj w x1)
    {x2 : V} (hx2r : x2 ∈ r 1) (hx2 : ∃ w ∈ F, G.Adj w x2) :
    (∃ a, (r 1).head? = some a ∧ ∃ w ∈ F, G.Adj w a) ∨
      (∃ b, (r 1).getLast? = some b ∧ ∃ w ∈ F, G.Adj w b) := by
  have hH := hc.hp
  choose a ha _ using fun i => rung_head (hr i)
  choose b hb _ using fun i => rung_last (hr i)
  obtain ⟨f, hfip, hfF, hout⟩ := run103 hc hr ha hb hx1r hx1C hx1 (Or.inl hx2r) hx2
  obtain ⟨h, hh⟩ := exists_head hfip.1
  rcases hout with hout | hout
  · have := (out4_facts hH hr ha hout).1 h hh 1 (by decide)
    exact Or.inl ⟨a 1, ha 1, h, hfF h (List.mem_of_mem_head? hh), this⟩
  · have := (out4_facts (swap_hp hH) (revP_rungs hH hr) (revP_head hb) hout).1 h hh 1 (by decide)
    exact Or.inr ⟨b 1, hb 1, h, hfF h (List.mem_of_mem_head? hh), this⟩
theorem caseC_inner (hc : Ctx G A C B F) {r : Fin 3 → List V}
    (hr : ∀ i, IsRung G (A i) (C i) (B i) (r i)) {a : Fin 3 → V}
    (ha : ∀ i, (r i).head? = some (a i))
    {x1 : V} (hx1r : x1 ∈ r 0) (hx1C : x1 ∈ C 0) (hx1 : ∃ w ∈ F, G.Adj w x1)
    {u : V} (hu : u ∈ F) (hua : G.Adj u (a 1) ∨ G.Adj u (a 2)) :
    (∀ l : Fin 3, l ≠ 0 → ∀ v ∈ r l, ∀ w ∈ F, G.Adj w v → w = u ∧ v = a l) ∧
    (∀ l : Fin 3, l ≠ 0 → G.Adj u (a l)) ∧
    ∃ f : List V, IsInducedPath G f ∧ (∀ v, v ∈ f ↔ v ∈ F) ∧ f.head? = some u ∧
      (∃ z k, f.getLast? = some z ∧ k ∈ r 0 ∧ k ≠ a 0 ∧ G.Adj z k) ∧
      (∀ v ∈ f, ∀ k ∈ r 0, k ≠ a 0 → G.Adj v k → f.getLast? = some v) := by
  have hH := hc.hp
  choose b hb _ using fun i => rung_last (hr i)
  have ham : ∀ l, a l ∈ r l := fun l => List.mem_of_mem_head? (ha l)
  have haA : ∀ l, a l ∈ A l := fun l => (rung_mem hH (hr l) (ham l)).1.mpr (ha l)
  have hbm : ∀ l, b l ∈ r l := fun l => List.mem_of_getLast? (hb l)
  have hbB : ∀ l, b l ∈ B l := fun l => (rung_mem hH (hr l) (hbm l)).2.1.mpr (hb l)
  obtain ⟨x2, hx2r, hx2⟩ : ∃ x2, (x2 ∈ r 1 ∨ x2 ∈ r 2) ∧ G.Adj u x2 := by
    rcases hua with h | h
    · exact ⟨_, Or.inl (ham 1), h⟩
    · exact ⟨_, Or.inr (ham 2), h⟩
  obtain ⟨f, hfip, hfF, hout⟩ := run103 hc hr ha hb hx1r hx1C hx1 hx2r ⟨u, hu, hx2⟩
  obtain ⟨h, hh⟩ := exists_head hfip.1
  have hmem : ∀ {v : V} {i : Fin 3}, v ∈ r i → v ∈ hpV A C B := fun {v i} hv =>
    ⟨i, (rung_mem hH (hr i) hv).2.2.2⟩
  rcases hout with hout | hout
  · obtain ⟨F1, ⟨z, k, hz, hk, hka, hzk⟩, F3, F4⟩ := out4_facts hH hr ha hout
    have hnl : ¬ HLocal A C B {a 1, k} := by
      refine nl_pair hH (by decide : (1 : Fin 3) ≠ 0) (rung_mem hH (hr 1) (ham 1)).2.2.2
        (rung_mem hH (hr 0) hk).2.2.2 ?_ ?_ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
      · rintro ⟨-, h2⟩
        have := (rung_mem hH (hr 0) hk).1.mp h2
        rw [ha 0] at this
        exact hka (Option.some_inj.mp this).symm
      · rintro ⟨h1, -⟩
        exact Set.disjoint_left.mp (hH.2.1 1).2.1 (haA 1) h1
    have hfeq := fill hc hfip hfF (hmem (ham 1)) (hmem hk)
      ⟨h, List.mem_of_mem_head? hh, F1 h hh 1 (by decide)⟩ ⟨z, List.mem_of_getLast? hz, hzk⟩ hnl
    have huf : u ∈ f := (hfeq u).mpr hu
    have hhu : f.head? = some u := by
      rcases hua with h1 | h1
      · exact (F3 u huf 1 (by decide) (a 1) (ham 1) h1).1
      · exact (F3 u huf 2 (by decide) (a 2) (ham 2) h1).1
    refine ⟨?_, fun l hl => F1 u hhu l hl, f, hfip, hfeq, hhu, ⟨z, k, hz, hk, hka, hzk⟩, F4⟩
    intro l hl v hv w hw hwv
    obtain ⟨h1, h2⟩ := F3 w ((hfeq w).mpr hw) l hl v hv hwv
    rw [hhu] at h1
    exact ⟨(Option.some_inj.mp h1).symm, h2⟩
  · exfalso
    obtain ⟨F1, ⟨z, k, hz, hk, hkb, hzk⟩, F3, F4⟩ :=
      out4_facts (swap_hp hH) (revP_rungs hH hr) (revP_head hb) hout
    have hk' : k ∈ r 0 := List.mem_reverse.mp hk
    have hnl : ¬ HLocal A C B {b 1, k} := by
      refine nl_pair hH (by decide : (1 : Fin 3) ≠ 0) (rung_mem hH (hr 1) (hbm 1)).2.2.2
        (rung_mem hH (hr 0) hk').2.2.2 ?_ ?_ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
      · rintro ⟨h1, -⟩
        exact Set.disjoint_left.mp (hH.2.1 1).2.1 h1 (hbB 1)
      · rintro ⟨-, h2⟩
        have := (rung_mem hH (hr 0) hk').2.1.mp h2
        rw [hb 0] at this
        exact hkb (Option.some_inj.mp this).symm
    have hfeq := fill hc hfip hfF (hmem (hbm 1)) (hmem hk')
      ⟨h, List.mem_of_mem_head? hh, F1 h hh 1 (by decide)⟩ ⟨z, List.mem_of_getLast? hz, hzk⟩ hnl
    have huf : u ∈ f := (hfeq u).mpr hu
    have key : ∀ l : Fin 3, l ≠ 0 → G.Adj u (a l) → False := by
      intro l hl h1
      have := (F3 u huf l hl (a l) (List.mem_reverse.mpr (ham l)) h1).2
      exact Set.disjoint_left.mp (hH.2.1 l).2.1 (haA l) (this ▸ hbB l)
    rcases hua with h1 | h1
    · exact key 1 (by decide) h1
    · exact key 2 (by decide) h1
theorem caseC (hc : Ctx G A C B F) {x1 : V} (hx1C : x1 ∈ C 0) (hx1 : ∃ w ∈ F, G.Adj w x1)
    {a1 : V} (ha1A : a1 ∈ A 1) (ha1 : ∃ w ∈ F, G.Adj w a1) : False := by
  have hH := hc.hp
  obtain ⟨r0, hr0, hx1r⟩ := exists_rung hH 0 (hpS_mem.mpr (Or.inr (Or.inl hx1C)))
  obtain ⟨r1, hr1, ha1r⟩ := exists_rung hH 1 (hpS_mem.mpr (Or.inl ha1A))
  have hr1h : r1.head? = some a1 := (rung_mem hH hr1 ha1r).1.mp ha1A
  obtain ⟨u, hu, hua⟩ := ha1
  obtain ⟨a0, ha0, -⟩ := rung_head hr0
  have rungs : ∀ l : Fin 3, ∀ v ∈ hpS A C B l, ∃ q aq, IsRung G (A l) (C l) (B l) q ∧ v ∈ q ∧
      q.head? = some aq ∧ (v ∈ A l → v = aq) := by
    intro l v hv
    obtain ⟨q, hq, hvq⟩ := exists_rung hH l hv
    obtain ⟨aq, haq, -⟩ := rung_head hq
    refine ⟨q, aq, hq, hvq, haq, fun hvA => ?_⟩
    have := (rung_mem hH hq hvq).1.mp hvA
    rw [haq] at this; exact (Option.some_inj.mp this).symm
  have headA : ∀ (l : Fin 3) (q : List V) (aq : V), IsRung G (A l) (C l) (B l) q →
      q.head? = some aq → aq ∈ A l := fun l q aq hq haq =>
    (rung_mem hH hq (List.mem_of_mem_head? haq)).1.mpr haq
  have side2 : ∀ q aq, IsRung G (A 2) (C 2) (B 2) q → q.head? = some aq →
      (∀ v ∈ q, ∀ w ∈ F, G.Adj w v → w = u ∧ v = aq) ∧ G.Adj u aq := by
    intro q aq hq haq
    have hR : ∀ i, IsRung G (A i) (C i) (B i) (![r0, r1, q] i) := by
      intro i; fin_cases i <;> assumption
    have haR : ∀ i, (![r0, r1, q] i).head? = some (![a0, a1, aq] i) := by
      intro i; fin_cases i <;> assumption
    obtain ⟨E1, E2, -⟩ := caseC_inner hc hR haR hx1r hx1C ⟨_, hx1.choose_spec.1,
      hx1.choose_spec.2⟩ hu (Or.inl hua)
    exact ⟨E1 2 (by decide), E2 2 (by decide)⟩
  have hS2 : ∀ v ∈ hpS A C B 2, ∀ w ∈ F, G.Adj w v → w = u ∧ v ∈ A 2 := by
    intro v hv w hw hwv
    obtain ⟨q, aq, hq, hvq, haq, -⟩ := rungs 2 v hv
    obtain ⟨h1, h2⟩ := (side2 q aq hq haq).1 v hvq w hw hwv
    exact ⟨h1, h2 ▸ headA 2 q aq hq haq⟩
  have hA2 : ∀ v ∈ A 2, G.Adj u v := by
    intro v hv
    obtain ⟨q, aq, hq, -, haq, he⟩ := rungs 2 v (hpS_mem.mpr (Or.inl hv))
    rw [he hv]; exact (side2 q aq hq haq).2
  obtain ⟨v2, hv2⟩ := (hH.1 2).1
  obtain ⟨r2, a2, hr2, -, ha2, he2⟩ := rungs 2 v2 (hpS_mem.mpr (Or.inl hv2))
  have hua2 : G.Adj u a2 := hA2 a2 (headA 2 r2 a2 hr2 ha2)
  have side1 : ∀ q aq, IsRung G (A 1) (C 1) (B 1) q → q.head? = some aq →
      (∀ v ∈ q, ∀ w ∈ F, G.Adj w v → w = u ∧ v = aq) ∧ G.Adj u aq := by
    intro q aq hq haq
    have hR : ∀ i, IsRung G (A i) (C i) (B i) (![r0, q, r2] i) := by
      intro i; fin_cases i <;> assumption
    have haR : ∀ i, (![r0, q, r2] i).head? = some (![a0, aq, a2] i) := by
      intro i; fin_cases i <;> assumption
    obtain ⟨E1, E2, -⟩ := caseC_inner hc hR haR hx1r hx1C ⟨_, hx1.choose_spec.1,
      hx1.choose_spec.2⟩ hu (Or.inr hua2)
    exact ⟨E1 1 (by decide), E2 1 (by decide)⟩
  have hS1 : ∀ v ∈ hpS A C B 1, ∀ w ∈ F, G.Adj w v → w = u ∧ v ∈ A 1 := by
    intro v hv w hw hwv
    obtain ⟨q, aq, hq, hvq, haq, -⟩ := rungs 1 v hv
    obtain ⟨h1, h2⟩ := (side1 q aq hq haq).1 v hvq w hw hwv
    exact ⟨h1, h2 ▸ headA 1 q aq hq haq⟩
  have hA1 : ∀ v ∈ A 1, G.Adj u v := by
    intro v hv
    obtain ⟨q, aq, hq, -, haq, he⟩ := rungs 1 v (hpS_mem.mpr (Or.inl hv))
    rw [he hv]; exact (side1 q aq hq haq).2
  have hR : ∀ i, IsRung G (A i) (C i) (B i) (![r0, r1, r2] i) := by
    intro i; fin_cases i <;> assumption
  have haR : ∀ i, (![r0, r1, r2] i).head? = some (![a0, a1, a2] i) := by
    intro i; fin_cases i <;> assumption
  obtain ⟨-, -, f, hfip, hfeq, hfu, ⟨z, k, hz, hk, hka, hzk⟩, honly⟩ :=
    caseC_inner hc hR haR hx1r hx1C ⟨_, hx1.choose_spec.1, hx1.choose_spec.2⟩ hu (Or.inl hua)
  have hka' : r0.head? ≠ some k := by
    intro e; rw [ha0] at e; exact hka (Option.some_inj.mp e).symm
  have honly' : ∀ x ∈ f, ∀ k ∈ r0, r0.head? ≠ some k → G.Adj x k → x = z := by
    intro x hx k hk hk0 hxk
    have hk0' : k ≠ a0 := by rintro rfl; exact hk0 ha0
    have := honly x hx k hk hk0' hxk
    rw [hz] at this; exact (Option.some_inj.mp this).symm
  have hdf : ∀ x ∈ f, x ∉ r0 := fun x hx hx' =>
    hc.disj x ((hfeq x).mp hx) ⟨0, (rung_mem hH hr0 hx').2.2.2⟩
  obtain ⟨t, ht0, htl, hq, hne0, hlast⟩ :=
    attach_suffix hfip hr0.1 hdf hz ⟨k, hk, hka', hzk⟩ honly'
  obtain ⟨b0, hb0, hb0B⟩ := rung_last hr0
  apply extendK hH hc.max 0 {u} (F \ {u}) ∅
  · intro w hw
    have : w ∈ F := by
      rcases hw with hw | hw | hw
      · rw [Set.mem_singleton_iff.mp hw]; exact hu
      · exact hw.1
      · exact absurd hw (Set.notMem_empty w)
    exact hc.disj w this
  · rw [Set.disjoint_singleton_left]; exact fun h => h.2 rfl
  · exact Set.disjoint_empty _
  · exact Set.disjoint_empty _
  · exact ⟨u, Or.inl rfl⟩
  · intro w hw l hl v hv
    have hwF : w ∈ F := by
      rcases hw with hw | hw | hw
      · rw [Set.mem_singleton_iff.mp hw]; exact hu
      · exact hw.1
      · exact absurd hw (Set.notMem_empty w)
    have hl' : l = 1 ∨ l = 2 := fin3_12 l hl
    simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, false_and, or_false]
    constructor
    · intro hwv
      rcases hl' with rfl | rfl
      · exact hS1 v hv w hwF hwv
      · exact hS2 v hv w hwF hwv
    · rintro ⟨rfl, hvA⟩
      rcases hl' with rfl | rfl
      · exact hA1 v hvA
      · exact hA2 v hvA
  · intro w hw
    have hwF : w ∈ F := by
      rcases hw with hw | hw | hw
      · rw [Set.mem_singleton_iff.mp hw]; exact hu
      · exact hw.1
      · exact absurd hw (Set.notMem_empty w)
    refine ⟨f ++ r0.drop t, ⟨hq, ⟨u, head_append hfu, Or.inr rfl⟩, ⟨b0, ?_, Or.inl hb0B⟩, ?_⟩,
      List.mem_append_left _ ((hfeq w).mpr hwF)⟩
    · rw [last_append (by rw [hlast]; exact hb0)]
    · intro v hv
      rw [mem_interior hq.2.1, head_append hfu, last_append (by rw [hlast]; exact hb0)] at hv
      obtain ⟨hv1, hv2, hv3⟩ := hv
      rcases List.mem_append.mp hv1 with hvf | hvr
      · exact Or.inr ⟨(hfeq v).mp hvf, fun e => hv2 (by rw [Set.mem_singleton_iff.mp e])⟩
      · left
        have hvr' := List.mem_of_mem_drop hvr
        refine (rung_mem hH hr0 hvr').2.2.1.mpr ((mem_interior hr0.1.2.1).mpr
          ⟨hvr', hne0 v hvr, ?_⟩)
        rw [hb0]; exact hv3
end CaseC
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
theorem mem_range_map {n : ℕ} {g : ℕ → V} {v : V} :
    v ∈ (List.range n).map g ↔ ∃ t, t < n ∧ g t = v := by
  simp [List.mem_map, List.mem_range]
theorem head_range_map {n : ℕ} (g : ℕ → V) : ((List.range (n + 1)).map g).head? = some (g 0) := by
  rw [List.range_succ_eq_map]; rfl
theorem last_range_map {n : ℕ} (g : ℕ → V) :
    ((List.range (n + 1)).map g).getLast? = some (g n) := by
  rw [List.range_succ, List.map_append, List.getLast?_append]; simp
theorem path_between [Fintype V] {G : SimpleGraph V} {F : Set V} (hF : IsConnectedSet G F)
    {x1 x2 : V} (hx1 : ∃ w ∈ F, G.Adj x1 w) (hx2 : ∃ w ∈ F, G.Adj x2 w) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (∀ v ∈ f, G.Adj x1 v ↔ f.head? = some v) ∧ (∀ v ∈ f, G.Adj x2 v ↔ f.getLast? = some v) := by
  classical
  obtain ⟨u, hu, hxu⟩ := hx1
  obtain ⟨w, hw, hxw⟩ := hx2
  set T := F.toFinset
  have hr : (SPGT.RR.Hgraph G T).Reachable u w := by
    let φ : G.induce F →g SPGT.RR.Hgraph G T :=
      ⟨fun x => x.1, fun {x y} hxy => ⟨hxy, Set.mem_toFinset.mpr x.2, Set.mem_toFinset.mpr y.2⟩⟩
    exact (hF u hu w hw).map φ
  obtain ⟨ℓ, q, hIP, hq0, hqℓ, hqT⟩ := SPGT.RR.exists_induced_path G T
    (Set.mem_toFinset.mpr hu) (Set.mem_toFinset.mpr hw) hr
  obtain ⟨s, -, hsℓ, hs, hsmax⟩ := SPGT.RR.exists_max (P := fun t => G.Adj x1 (q t)) (i := 0)
    (j := ℓ) ⟨0, le_rfl, Nat.zero_le _, by show G.Adj x1 (q 0); rw [hq0]; exact hxu⟩
  obtain ⟨e, hse, heℓ, he, hemin⟩ := SPGT.RR.exists_min (P := fun t => G.Adj x2 (q t)) (i := s)
    (j := ℓ) ⟨ℓ, hsℓ, le_rfl, by show G.Adj x2 (q ℓ); rw [hqℓ]; exact hxw⟩
  have hsub := hIP.sub s e hse heℓ
  refine ⟨(List.range (e - s + 1)).map (fun t => q (s + t)), SPGT.RR.isInducedPath_of_IP hsub,
    ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_range_map.mp hv
    exact Set.mem_toFinset.mp (hqT _ (by omega))
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_range_map.mp hv
    rw [head_range_map, Option.some_inj]
    constructor
    · intro h
      by_contra hne
      have ht0 : t ≠ 0 := by rintro rfl; exact hne (by simp)
      exact hsmax (s + t) (by omega) (by omega) h
    · intro h
      have := hIP.inj (s + 0) (s + t) (by omega) (by omega) h
      have ht0 : t = 0 := by omega
      subst ht0; simpa using hs
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_range_map.mp hv
    rw [last_range_map, Option.some_inj]
    constructor
    · intro h
      by_contra hne
      have hte : t ≠ e - s := by rintro rfl; exact hne rfl
      exact hemin (s + t) (by omega) (by omega) h
    · intro h
      have := hIP.inj (s + (e - s)) (s + t) (by omega) (by omega) h
      have : s + t = e := by omega
      rw [this]; exact he
theorem reach_along {G : SimpleGraph V} {T : Finset V} {p : List V} (hp : IsInducedPath G p)
    {s t : ℕ} (hst : s ≤ t) (ht : t < p.length)
    (hT : ∀ m (hm : m < p.length), s ≤ m → m ≤ t → p[m] ∈ T) :
    (SPGT.RR.Hgraph G T).Reachable p[s] p[t] := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine (ih (by omega) (fun m hm h1 h2 => hT m hm h1 (by omega))).trans
      (SimpleGraph.Adj.reachable ⟨?_, hT k (by omega) hk (by omega), hT (k + 1) ht (by omega) le_rfl⟩)
    have := (hp.2.2 ⟨k, by omega⟩ ⟨k + 1, ht⟩).mpr (Or.inl rfl)
    simpa using this
section Splice
variable [Fintype V] {G : SimpleGraph V} {A C B : Fin 3 → Set V}
open Classical in
theorem rung_of_reach (hH : IsHyperprism G A C B) (i : Fin 3) {a b : V} (ha : a ∈ A i)
    (hb : b ∈ B i)
    (hr : (SPGT.RR.Hgraph G (insert a (insert b (C i).toFinset))).Reachable a b) :
    ∃ p, IsRung G (A i) (C i) (B i) p ∧ p.head? = some a ∧ p.getLast? = some b := by
  obtain ⟨ℓ, q, hIP, hq0, hqℓ, hqT⟩ := SPGT.RR.exists_induced_path G _
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hr
  set p := (List.range (ℓ + 1)).map q
  have hp := SPGT.RR.isInducedPath_of_IP hIP
  have hph : p.head? = some a := by rw [head_range_map, hq0]
  have hpl : p.getLast? = some b := by rw [last_range_map, hqℓ]
  refine ⟨p, ⟨hp, ⟨a, hph, ha⟩, ⟨b, hpl, hb⟩, ?_⟩, hph, hpl⟩
  intro v hv
  rw [mem_interior hp.2.1, hph, hpl] at hv
  obtain ⟨hv1, hv2, hv3⟩ := hv
  obtain ⟨t, ht, rfl⟩ := mem_range_map.mp hv1
  have := hqT t (by omega)
  simp only [Finset.mem_insert, Set.mem_toFinset] at this
  rcases this with h | h | h
  · exact absurd (by rw [h]) hv2
  · exact absurd (by rw [h]) hv3
  · exact h
open Classical in
theorem two_rungs (hH : IsHyperprism G A C B) {i : Fin 3} {A1 B1 : Set V}
    (hr : ∀ p, IsRung G (A i) (C i) (B i) p → ∀ x y, p.head? = some x → p.getLast? = some y →
      (x ∈ A1 ↔ y ∈ B1))
    {p q : List V} (hp : IsRung G (A i) (C i) (B i) p) (hq : IsRung G (A i) (C i) (B i) q)
    {xp xq : V} (hxp : p.head? = some xp) (hxq : q.head? = some xq) (h1 : xp ∈ A1)
    (h2 : xq ∉ A1) :
    (∀ x ∈ p, x ∉ q) ∧ ∀ x ∈ p, ∀ y ∈ q, G.Adj x y →
      (p.head? = some x ∧ q.head? = some y) ∨ (p.getLast? = some x ∧ q.getLast? = some y) := by
  obtain ⟨bp, hbp, hbpB⟩ := rung_last hp
  obtain ⟨bq, hbq, hbqB⟩ := rung_last hq
  have hxpA : xp ∈ A i := (rung_mem hH hp (List.mem_of_mem_head? hxp)).1.mpr hxp
  have hxqA : xq ∈ A i := (rung_mem hH hq (List.mem_of_mem_head? hxq)).1.mpr hxq
  have hbp1 : bp ∈ B1 := (hr p hp xp bp hxp hbp).mp h1
  have hbq1 : bq ∉ B1 := fun h => h2 ((hr q hq xq bq hxq hbq).mpr h)
  have hlp := rung_len hH hp
  have hlq := rung_len hH hq
  have hndp := hp.1.2.1
  have hndq := hq.1.2.1
  have noPQ : ¬ (SPGT.RR.Hgraph G (insert xp (insert bq (C i).toFinset))).Reachable xp bq := by
    intro hreach
    obtain ⟨r, hr', hrh, hrl⟩ := rung_of_reach hH i hxpA hbqB hreach
    exact hbq1 ((hr r hr' xp bq hrh hrl).mp h1)
  have noQP : ¬ (SPGT.RR.Hgraph G (insert xq (insert bp (C i).toFinset))).Reachable xq bp := by
    intro hreach
    obtain ⟨r, hr', hrh, hrl⟩ := rung_of_reach hH i hxqA hbpB hreach
    exact h2 ((hr r hr' xq bp hrh hrl).mpr hbp1)
  have hp0 : p[0] = xp := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hxp
    exact Option.some_inj.mp hxp
  have hq0 : q[0] = xq := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hxq
    exact Option.some_inj.mp hxq
  have hpl : p[p.length - 1] = bp := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hbp
    exact Option.some_inj.mp hbp
  have hql : q[q.length - 1] = bq := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hbq
    exact Option.some_inj.mp hbq
  have intp : ∀ m (hm : m < p.length), 0 < m → m + 1 < p.length → p[m] ∈ C i := by
    intro m hm h0 h1
    refine (rung_mem hH hp (List.getElem_mem hm)).2.2.1.mpr ((mem_interior hndp).mpr
      ⟨List.getElem_mem hm, ?_, ?_⟩)
    · rw [Ne, head_iff hndp]; omega
    · rw [Ne, last_iff hndp]; omega
  have intq : ∀ m (hm : m < q.length), 0 < m → m + 1 < q.length → q[m] ∈ C i := by
    intro m hm h0 h1
    refine (rung_mem hH hq (List.getElem_mem hm)).2.2.1.mpr ((mem_interior hndq).mpr
      ⟨List.getElem_mem hm, ?_, ?_⟩)
    · rw [Ne, head_iff hndq]; omega
    · rw [Ne, last_iff hndq]; omega
  have rp : ∀ (T : Finset V), xp ∈ T → (∀ c ∈ C i, c ∈ T) → ∀ s (hs : s < p.length),
      s + 1 < p.length → (SPGT.RR.Hgraph G T).Reachable xp p[s] := by
    intro T hT hC s hs hs1
    rw [← hp0]
    refine reach_along hp.1 (Nat.zero_le _) hs (fun m hm h1 h2 => ?_)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [hp0]; exact hT
    · exact hC _ (intp m hm h (by omega))
  have rq : ∀ (T : Finset V), bq ∈ T → (∀ c ∈ C i, c ∈ T) → ∀ s (hs : s < q.length),
      0 < s → (SPGT.RR.Hgraph G T).Reachable q[s] bq := by
    intro T hT hC s hs hs0
    rw [← hql]
    refine reach_along hq.1 (by omega) (by omega) (fun m hm h1 h2 => ?_)
    by_cases h : m + 1 < q.length
    · exact hC _ (intq m hm (by omega) h)
    · have : m = q.length - 1 := by omega
      subst this; rw [hql]; exact hT
  have rq' : ∀ (T : Finset V), xq ∈ T → (∀ c ∈ C i, c ∈ T) → ∀ s (hs : s < q.length),
      s + 1 < q.length → (SPGT.RR.Hgraph G T).Reachable xq q[s] := by
    intro T hT hC s hs hs1
    rw [← hq0]
    refine reach_along hq.1 (Nat.zero_le _) hs (fun m hm h1 h2 => ?_)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [hq0]; exact hT
    · exact hC _ (intq m hm h (by omega))
  have rp' : ∀ (T : Finset V), bp ∈ T → (∀ c ∈ C i, c ∈ T) → ∀ s (hs : s < p.length),
      0 < s → (SPGT.RR.Hgraph G T).Reachable p[s] bp := by
    intro T hT hC s hs hs0
    rw [← hpl]
    refine reach_along hp.1 (by omega) (by omega) (fun m hm h1 h2 => ?_)
    by_cases h : m + 1 < p.length
    · exact hC _ (intp m hm (by omega) h)
    · have : m = p.length - 1 := by omega
      subst this; rw [hpl]; exact hT
  set T1 := insert xp (insert bq (C i).toFinset)
  set T2 := insert xq (insert bp (C i).toFinset)
  have T1a : xp ∈ T1 := Finset.mem_insert_self _ _
  have T1b : bq ∈ T1 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have T1c : ∀ c ∈ C i, c ∈ T1 := fun c hc =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hc))
  have T2a : xq ∈ T2 := Finset.mem_insert_self _ _
  have T2b : bp ∈ T2 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have T2c : ∀ c ∈ C i, c ∈ T2 := fun c hc =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hc))
  have hxpbp : xp ≠ bp := fun e => Set.disjoint_left.mp (hH.2.1 i).2.1 hxpA (e ▸ hbpB)
  constructor
  · intro x hx hxq'
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨m, hm, hm'⟩ := List.getElem_of_mem hxq'
    by_cases hs0 : s = 0
    · subst hs0
      have := (rung_mem hH hq hxq').1.mp (by rw [hp0]; exact hxpA)
      rw [hxq, hp0] at this
      exact h2 (by rw [Option.some_inj.mp this]; exact h1)
    · by_cases hsl : s + 1 = p.length
      · have hB : p[s] ∈ B i := (rung_mem hH hp hx).2.1.mpr (by rw [last_iff hndp]; exact hsl)
        have := (rung_mem hH hq hxq').2.1.mp hB
        rw [hbq] at this
        have e : bq = p[s] := Option.some_inj.mp this
        have : p[s] = bp := by rw [← hpl]; congr 1; omega
        exact hbq1 (e ▸ this ▸ hbp1)
      · apply noPQ
        refine (rp T1 T1a T1c s hs (by omega)).trans ?_
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; rw [hq0] at hm'
            have := (rung_mem hH hp hx).1.mp (by rw [← hm']; exact hxqA)
            rw [head_iff hndp] at this; omega
          · exact h
        rw [← hm']
        exact rq T1 T1b T1c m hm hm0
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
    rw [head_iff hndp, head_iff hndq, last_iff hndp, last_iff hndq]
    by_contra hcon
    have c1 : ¬ (s + 1 < p.length ∧ 0 < m) := by
      rintro ⟨h1', h2'⟩
      apply noPQ
      have hxT : p[s] ∈ T1 := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; rw [hp0]; exact T1a
        · exact T1c _ (intp s hs h h1')
      have hyT : q[m] ∈ T1 := by
        by_cases h : m + 1 < q.length
        · exact T1c _ (intq m hm h2' h)
        · have : m = q.length - 1 := by omega
          subst this; rw [hql]; exact T1b
      exact (rp T1 T1a T1c s hs h1').trans ((SimpleGraph.Adj.reachable
        (G := SPGT.RR.Hgraph G T1) ⟨hxy, hxT, hyT⟩).trans (rq T1 T1b T1c m hm h2'))
    have c2 : ¬ (0 < s ∧ m + 1 < q.length) := by
      rintro ⟨h1', h2'⟩
      apply noQP
      have hyT : q[m] ∈ T2 := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; rw [hq0]; exact T2a
        · exact T2c _ (intq m hm h h2')
      have hxT : p[s] ∈ T2 := by
        by_cases h : s + 1 < p.length
        · exact T2c _ (intp s hs h1' h)
        · have : s = p.length - 1 := by omega
          subst this; rw [hpl]; exact T2b
      exact (rq' T2 T2a T2c m hm h2').trans ((SimpleGraph.Adj.reachable
        (G := SPGT.RR.Hgraph G T2) ⟨hxy.symm, hyT, hxT⟩).trans (rp' T2 T2b T2c s hs h1'))
    omega
end Splice
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
def Ty (G : SimpleGraph V) (A C B A1 : Fin 3 → Set V) (i : Fin 3) (v : V) : Prop :=
  ∃ p, IsRung G (A i) (C i) (B i) p ∧ v ∈ p ∧ ∃ x, p.head? = some x ∧ x ∈ A1 i
def Ny (G : SimpleGraph V) (A C B A1 : Fin 3 → Set V) (i : Fin 3) (v : V) : Prop :=
  ∃ p, IsRung G (A i) (C i) (B i) p ∧ v ∈ p ∧ ∃ x, p.head? = some x ∧ x ∉ A1 i
def rowOf (i : Fin 3) : Fin 3 := if i = 0 then 0 else 1
theorem rowOf_ne2 (i : Fin 3) : rowOf i ≠ 2 := by unfold rowOf; split_ifs <;> decide
def Dst (G : SimpleGraph V) (A C B A1 : Fin 3 → Set V) (D : Fin 3 → Set V) (X : Set V)
    (r : Fin 3) : Set V :=
  {v | (∃ i, v ∈ D i ∧ Ty G A C B A1 i v ∧ rowOf i = r) ∨
    (∃ i, v ∈ D i ∧ Ny G A C B A1 i v ∧ r = 2) ∨ (r = 2 ∧ v ∈ X)}
section Split
variable [Fintype V] {G : SimpleGraph V} {A C B A1 B1 : Fin 3 → Set V}
theorem dst_old (hH : IsHyperprism G A C B) {D : Fin 3 → Set V}
    (hD : ∀ j, D j ⊆ hpS A C B j) {X : Set V} (hX : ∀ w ∈ X, w ∉ hpV A C B) {i : Fin 3} {v : V}
    (hv : v ∈ hpS A C B i) (r : Fin 3) :
    v ∈ Dst G A C B A1 D X r ↔
      v ∈ D i ∧ ((Ty G A C B A1 i v ∧ rowOf i = r) ∨ (Ny G A C B A1 i v ∧ r = 2)) := by
  have hj : ∀ j, v ∈ D j → j = i := fun j hj => by
    by_contra hne; exact side_disj hH hne (hD j hj) hv
  constructor
  · rintro (⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩ | ⟨-, h⟩)
    · cases hj j h1; exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · cases hj j h1; exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
    · exact absurd ⟨i, hv⟩ (hX v h)
  · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact Or.inl ⟨i, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨i, h1, h2, h3⟩)
theorem dst_new {D : Fin 3 → Set V} (hD : ∀ j, D j ⊆ hpS A C B j) {X : Set V} {w : V}
    (hw : w ∉ hpV A C B) (r : Fin 3) : w ∈ Dst G A C B A1 D X r ↔ r = 2 ∧ w ∈ X := by
  constructor
  · rintro (⟨j, h1, -⟩ | ⟨j, h1, -⟩ | h)
    · exact absurd ⟨j, hD j h1⟩ hw
    · exact absurd ⟨j, hD j h1⟩ hw
    · exact h
  · intro h; exact Or.inr (Or.inr h)
theorem subA : ∀ j, A j ⊆ hpS A C B j := fun j v hv => hpS_mem.mpr (Or.inl hv)
theorem subC : ∀ j, C j ⊆ hpS A C B j := fun j v hv => hpS_mem.mpr (Or.inr (Or.inl hv))
theorem subB : ∀ j, B j ⊆ hpS A C B j := fun j v hv => hpS_mem.mpr (Or.inr (Or.inr hv))
variable (hH : IsHyperprism G A C B) (hA1 : ∀ i, A1 i ⊆ A i)
  (hr : ∀ i p, IsRung G (A i) (C i) (B i) p → ∀ x y, p.head? = some x → p.getLast? = some y →
    (x ∈ A1 i ↔ y ∈ B1 i))
include hH hr
theorem ty_cover {i : Fin 3} {v : V} (hv : v ∈ hpS A C B i) :
    Ty G A C B A1 i v ∨ Ny G A C B A1 i v := by
  obtain ⟨p, hp, hvp⟩ := exists_rung hH i hv
  obtain ⟨x, hx, -⟩ := rung_head hp
  by_cases h : x ∈ A1 i
  · exact Or.inl ⟨p, hp, hvp, x, hx, h⟩
  · exact Or.inr ⟨p, hp, hvp, x, hx, h⟩
theorem ty_excl {i : Fin 3} {v : V} (h1 : Ty G A C B A1 i v) (h2 : Ny G A C B A1 i v) : False := by
  obtain ⟨p, hp, hvp, x, hx, hxA⟩ := h1
  obtain ⟨q, hq, hvq, y, hy, hyA⟩ := h2
  exact (two_rungs hH (hr i) hp hq hx hy hxA hyA).1 v hvp hvq
theorem ty_A {i : Fin 3} {v : V} (hv : v ∈ A i) : Ty G A C B A1 i v ↔ v ∈ A1 i := by
  constructor
  · rintro ⟨p, hp, hvp, x, hx, hxA⟩
    have := (rung_mem hH hp hvp).1.mp hv
    rw [hx] at this; rwa [Option.some_inj.mp this] at hxA
  · intro h
    obtain ⟨p, hp, hvp⟩ := exists_rung hH i (subA i hv)
    exact ⟨p, hp, hvp, v, (rung_mem hH hp hvp).1.mp hv, h⟩
theorem ty_B {i : Fin 3} {v : V} (hv : v ∈ B i) : Ty G A C B A1 i v ↔ v ∈ B1 i := by
  constructor
  · rintro ⟨p, hp, hvp, x, hx, hxA⟩
    exact (hr i p hp x v hx ((rung_mem hH hp hvp).2.1.mp hv)).mp hxA
  · intro h
    obtain ⟨p, hp, hvp⟩ := exists_rung hH i (subB i hv)
    obtain ⟨x, hx, -⟩ := rung_head hp
    exact ⟨p, hp, hvp, x, hx, (hr i p hp x v hx ((rung_mem hH hp hvp).2.1.mp hv)).mpr h⟩
theorem ty_edge (hca : ∀ i, ∀ x ∈ A1 i, ∀ y ∈ A i, y ∉ A1 i → G.Adj x y)
    (hcb : ∀ i, ∀ x ∈ B1 i, ∀ y ∈ B i, y ∉ B1 i → G.Adj x y)
    {i : Fin 3} {x y : V} (h1 : Ty G A C B A1 i x) (h2 : Ny G A C B A1 i y) :
    G.Adj x y ↔ (x ∈ A i ∧ y ∈ A i) ∨ (x ∈ B i ∧ y ∈ B i) := by
  constructor
  · intro hxy
    obtain ⟨p, hp, hxp, a, ha, haA⟩ := h1
    obtain ⟨q, hq, hyq, b, hb, hbA⟩ := h2
    rcases (two_rungs hH (hr i) hp hq ha hb haA hbA).2 x hxp y hyq hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨(rung_mem hH hp hxp).1.mpr e1, (rung_mem hH hq hyq).1.mpr e2⟩
    · exact Or.inr ⟨(rung_mem hH hp hxp).2.1.mpr e1, (rung_mem hH hq hyq).2.1.mpr e2⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine hca i x ((ty_A hH hr hx).mp h1) y hy fun h => ?_
      exact ty_excl hH hr ((ty_A hH hr hy).mpr h) h2
    · refine hcb i x ((ty_B hH hr hx).mp h1) y hy fun h => ?_
      exact ty_excl hH hr ((ty_B hH hr hy).mpr h) h2
theorem ty_rung {i : Fin 3} {p : List V} (hp : IsRung G (A i) (C i) (B i) p) {x : V}
    (hx : p.head? = some x) (hxA : x ∈ A1 i) : ∀ v ∈ p, Ty G A C B A1 i v :=
  fun v hv => ⟨p, hp, hv, x, hx, hxA⟩
theorem ny_rung {i : Fin 3} {p : List V} (hp : IsRung G (A i) (C i) (B i) p) {x : V}
    (hx : p.head? = some x) (hxA : x ∉ A1 i) : ∀ v ∈ p, Ny G A C B A1 i v :=
  fun v hv => ⟨p, hp, hv, x, hx, hxA⟩
end Split
section Split2
variable [Fintype V] {G : SimpleGraph V} {A C B A1 B1 : Fin 3 → Set V}
theorem lift_rung (hH : IsHyperprism G A C B) {X Y Z : Set V} {i r : Fin 3} {p : List V}
    (hp : IsRung G (A i) (C i) (B i) p)
    (hT : ∀ v ∈ p, (Ty G A C B A1 i v ∧ rowOf i = r) ∨ (Ny G A C B A1 i v ∧ r = 2)) :
    IsRung G (Dst G A C B A1 A X r) (Dst G A C B A1 C Y r) (Dst G A C B A1 B Z r) p := by
  obtain ⟨h1, ⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩, h4⟩ := hp
  have hx' := List.mem_of_mem_head? hx
  have hy' := List.mem_of_getLast? hy
  refine ⟨h1, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩, fun v hv => ?_⟩
  · rcases hT x hx' with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨i, hxA, a, b⟩
    · exact Or.inr (Or.inl ⟨i, hxA, a, b⟩)
  · rcases hT y hy' with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨i, hyB, a, b⟩
    · exact Or.inr (Or.inl ⟨i, hyB, a, b⟩)
  · have hvp := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
    rcases hT v hvp with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨i, h4 v hv, a, b⟩
    · exact Or.inr (Or.inl ⟨i, h4 v hv, a, b⟩)
theorem splitHP (hG : IsBerge G) (hH : IsHyperprism G A C B)
    (hmax : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
      hpV A' C' B' ⊆ hpV A C B)
    (hA1 : ∀ i, A1 i ⊆ A i) (hB1 : ∀ i, B1 i ⊆ B i)
    (hr : ∀ i p, IsRung G (A i) (C i) (B i) p → ∀ x y, p.head? = some x → p.getLast? = some y →
      (x ∈ A1 i ↔ y ∈ B1 i))
    (hca : ∀ i, ∀ x ∈ A1 i, ∀ y ∈ A i, y ∉ A1 i → G.Adj x y)
    (hcb : ∀ i, ∀ x ∈ B1 i, ∀ y ∈ B i, y ∉ B1 i → G.Adj x y)
    (hne0 : (A1 0).Nonempty) (hne12 : (A1 1).Nonempty ∨ (A1 2).Nonempty)
    (u : V) (M E : Set V) (hu : u ∉ hpV A C B) (hM : ∀ w ∈ M, w ∉ hpV A C B)
    (hE : ∀ w ∈ E, w ∉ hpV A C B) (huM : u ∉ M) (huE : u ∉ E) (hME : ∀ w ∈ M, w ∉ E)
    (hadju : ∀ i, ∀ v ∈ hpS A C B i, (G.Adj u v ↔ v ∈ A1 i))
    (hadjM : ∀ w ∈ M, ∀ i, ∀ v ∈ hpS A C B i, G.Adj w v → v ∈ B i ∧ v ∉ B1 i)
    (hadjE : ∀ w ∈ E, ∀ i, ∀ v ∈ hpS A C B i, (G.Adj w v ↔ v ∈ B1 i))
    (q : List V) (hq : IsInducedPath G q) (hq3 : 3 ≤ q.length) (hqh : q.head? = some u)
    (hql : ∃ y, q.getLast? = some y ∧ (y ∈ E ∨ ∃ i, y ∈ B i ∧ y ∉ B1 i))
    (hqint : ∀ v ∈ q.tail.dropLast, v ∈ M) (hqcov : ∀ w, w ∈ M ∨ w ∈ E → w ∈ q) : False := by
  set As := Dst G A C B A1 A {u}
  set Cs := Dst G A C B A1 C M
  set Bs := Dst G A C B A1 B E
  have hX1 : ∀ w ∈ ({u} : Set V), w ∉ hpV A C B := by
    intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hu
  have oA := fun {i} {v} (hv : v ∈ hpS A C B i) r => dst_old (A1 := A1) hH subA hX1 hv r
  have oC := fun {i} {v} (hv : v ∈ hpS A C B i) r => dst_old (A1 := A1) hH subC hM hv r
  have oB := fun {i} {v} (hv : v ∈ hpS A C B i) r => dst_old (A1 := A1) hH subB hE hv r
  have oS : ∀ {i v} (hv : v ∈ hpS A C B i) r, v ∈ hpS As Cs Bs r ↔
      ((Ty G A C B A1 i v ∧ rowOf i = r) ∨ (Ny G A C B A1 i v ∧ r = 2)) := by
    intro i v hv r
    rw [hpS_mem, oA hv, oC hv, oB hv]
    have := hpS_mem.mp hv
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      rcases this with h' | h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr (Or.inl ⟨h', h⟩)
      · exact Or.inr (Or.inr ⟨h', h⟩)
  have nA := fun {w} (hw : w ∉ hpV A C B) r => dst_new (G := G) (A1 := A1) (D := A) (X := {u}) subA hw r
  have nC := fun {w} (hw : w ∉ hpV A C B) r => dst_new (G := G) (A1 := A1) (D := C) (X := M) subC hw r
  have nB := fun {w} (hw : w ∉ hpV A C B) r => dst_new (G := G) (A1 := A1) (D := B) (X := E) subB hw r
  have nS : ∀ {w} (hw : w ∉ hpV A C B) r, w ∈ hpS As Cs Bs r ↔
      r = 2 ∧ (w = u ∨ w ∈ M ∨ w ∈ E) := by
    intro w hw r
    rw [hpS_mem, nA hw, nC hw, nB hw, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr (Or.inl h2)⟩
      · exact ⟨h1, Or.inr (Or.inr h2)⟩
    · rintro ⟨h1, h2 | h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have len3 : ∀ i p, IsRung G (A i) (C i) (B i) p → 3 ≤ p.length := by
    intro i p hp
    obtain ⟨k, hk⟩ := rungs_even hG hH i p hp
    have := rung_len hH hp
    omega
  have rowNE : ∀ i (x : V), x ∈ A1 i →
      (As (rowOf i)).Nonempty ∧ (Cs (rowOf i)).Nonempty ∧ (Bs (rowOf i)).Nonempty := by
    intro i x hx
    obtain ⟨p, hp, hxp⟩ := exists_rung hH i (subA i (hA1 i hx))
    have hxh := (rung_mem hH hp hxp).1.mp (hA1 i hx)
    have hT := ty_rung hH hr hp hxh hx
    have hl := lift_rung (A1 := A1) (X := {u}) (Y := M) (Z := E) hH hp
      (fun v hv => Or.inl ⟨hT v hv, rfl⟩)
    obtain ⟨y, hy, hyB⟩ := hl.2.2.1
    refine ⟨⟨x, ?_⟩, ?_, ⟨y, hyB⟩⟩
    · obtain ⟨x', hx', hxA'⟩ := hl.2.1
      rw [hxh] at hx'; rwa [← Option.some_inj.mp hx'] at hxA'
    · have h3 := len3 i p hp
      have hm : p[1] ∈ p.tail.dropLast := by
        rw [mem_interior hp.1.2.1, Ne, head_iff hp.1.2.1, Ne, last_iff hp.1.2.1]
        exact ⟨List.getElem_mem _, by omega, by omega⟩
      exact ⟨_, hl.2.2.2 _ hm⟩
  have hH' : IsHyperprism G As Cs Bs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      obtain ⟨a0, ha0⟩ := hne0
      have h0 := rowNE 0 a0 ha0
      have e0 : rowOf (0 : Fin 3) = 0 := rfl
      rw [e0] at h0
      fin_cases r
      · exact h0
      · rcases hne12 with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact rowNE 1 a ha
        · exact rowNE 2 a ha
      · obtain ⟨y, hy, hyq⟩ := hql
        have hu2 : u ∈ As 2 := (nA hu 2).mpr ⟨rfl, rfl⟩
        refine ⟨⟨u, hu2⟩, ?_, ?_⟩
        · have hm : q[1] ∈ q.tail.dropLast := by
            rw [mem_interior hq.2.1, Ne, head_iff hq.2.1, Ne, last_iff hq.2.1]
            exact ⟨List.getElem_mem _, by omega, by omega⟩
          have := hqint _ hm
          exact ⟨_, (nC (hM _ this) 2).mpr ⟨rfl, this⟩⟩
        · rcases hyq with hyE | ⟨i, hyB, hyB1⟩
          · exact ⟨y, (nB (hE y hyE) 2).mpr ⟨rfl, hyE⟩⟩
          · refine ⟨y, (oB (subB i hyB) 2).mpr ⟨hyB, Or.inr ⟨?_, rfl⟩⟩⟩
            rcases ty_cover hH hr (subB i hyB) with h | h
            · exact absurd ((ty_B hH hr hyB).mp h) hyB1
            · exact h
    · intro r
      have key : ∀ (D D' : Fin 3 → Set V) (X X' : Set V), (∀ j, D j ⊆ hpS A C B j) →
          (∀ j, D' j ⊆ hpS A C B j) → (∀ w ∈ X, w ∉ hpV A C B) → (∀ w ∈ X', w ∉ hpV A C B) →
          (∀ j, Disjoint (D j) (D' j)) → Disjoint X X' →
          Disjoint (Dst G A C B A1 D X r) (Dst G A C B A1 D' X' r) := by
        intro D D' X X' hD hD' hX hX' hDD hXX
        rw [Set.disjoint_left]
        intro v h1 h2
        by_cases hv : v ∈ hpV A C B
        · obtain ⟨i, hvi⟩ := hv
          exact Set.disjoint_left.mp (hDD i) ((dst_old hH hD hX hvi r).mp h1).1
            ((dst_old hH hD' hX' hvi r).mp h2).1
        · exact Set.disjoint_left.mp hXX ((dst_new hD hv r).mp h1).2 ((dst_new hD' hv r).mp h2).2
      refine ⟨key _ _ _ _ subA subC hX1 hM (fun j => (hH.2.1 j).1) ?_,
        key _ _ _ _ subA subB hX1 hE (fun j => (hH.2.1 j).2.1) ?_,
        key _ _ _ _ subC subB hM hE (fun j => (hH.2.1 j).2.2) ?_⟩
      · rw [Set.disjoint_singleton_left]; exact huM
      · rw [Set.disjoint_singleton_left]; exact huE
      · rw [Set.disjoint_left]; exact hME
    · intro r s hrs
      rw [Set.disjoint_left]
      intro v h1 h2
      by_cases hv : v ∈ hpV A C B
      · obtain ⟨i, hvi⟩ := hv
        rcases (oS hvi r).mp h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
          rcases (oS hvi s).mp h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact hrs (b1.symm.trans b2)
        · exact ty_excl hH hr a1 a2
        · exact ty_excl hH hr a2 a1
        · exact hrs (b1.trans b2.symm)
      · exact hrs (((nS hv r).mp h1).1.trans ((nS hv s).mp h2).1.symm)
    · 
      have newOld : ∀ w, w ∉ hpV A C B → (w = u ∨ w ∈ M ∨ w ∈ E) → ∀ j y,
          y ∈ hpS A C B j → Ty G A C B A1 j y →
          (G.Adj w y ↔ (w = u ∧ y ∈ A j) ∨ (w ∈ E ∧ y ∈ B j)) := by
        intro w hw hwX j y hy hty
        rcases hwX with rfl | hwM | hwE
        · rw [hadju j y hy]
          have : w ∉ E := huE
          constructor
          · intro h; exact Or.inl ⟨rfl, hA1 j h⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact (ty_A hH hr h).mp hty
            · exact absurd h this
        · have hwu : w ≠ u := fun e => huM (e ▸ hwM)
          have hwE : w ∉ E := hME w hwM
          constructor
          · intro h
            obtain ⟨hB, hB1⟩ := hadjM w hwM j y hy h
            exact absurd ((ty_B hH hr hB).mp hty) hB1
          · rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact absurd h hwu
            · exact absurd h hwE
        · have hwu : w ≠ u := fun e => huE (e ▸ hwE)
          rw [hadjE w hwE j y hy]
          constructor
          · intro h; exact Or.inr ⟨hwE, hB1 j h⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h hwu
            · exact (ty_B hH hr h).mp hty
      have memA_old : ∀ {i v} (hv : v ∈ hpS A C B i) r, v ∈ hpS As Cs Bs r →
          (v ∈ As r ↔ v ∈ A i) := by
        intro i v hv r h
        rw [oA hv r]; rw [oS hv r] at h; exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
      have memB_old : ∀ {i v} (hv : v ∈ hpS A C B i) r, v ∈ hpS As Cs Bs r →
          (v ∈ Bs r ↔ v ∈ B i) := by
        intro i v hv r h
        rw [oB hv r]; rw [oS hv r] at h; exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
      have main : ∀ r s, r ≠ s → ∀ x ∈ hpS As Cs Bs r, ∀ y ∈ hpS As Cs Bs s, x ∈ hpV A C B →
          (G.Adj x y ↔ (x ∈ As r ∧ y ∈ As s) ∨ (x ∈ Bs r ∧ y ∈ Bs s)) := by
        intro r s hrs x hx y hy hxo
        obtain ⟨i, hxi⟩ := hxo
        rw [memA_old hxi r hx, memB_old hxi r hx]
        by_cases hyo : y ∈ hpV A C B
        · obtain ⟨j, hyj⟩ := hyo
          rw [memA_old hyj s hy, memB_old hyj s hy]
          by_cases hij : i = j
          · subst hij
            rcases (oS hxi r).mp hx with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
              rcases (oS hyj s).mp hy with ⟨a2, b2⟩ | ⟨a2, b2⟩
            · exact absurd (b1.symm.trans b2) hrs
            · exact ty_edge hH hr hca hcb a1 a2
            · rw [G.adj_comm, ty_edge hH hr hca hcb a2 a1]; tauto
            · exact absurd (b1.trans b2.symm) hrs
          · exact hH.2.2.2.1 i j hij x hxi y hyj
        · obtain ⟨hs2, hyX⟩ := (nS hyo s).mp hy
          have hty : Ty G A C B A1 i x := by
            rcases (oS hxi r).mp hx with ⟨a1, -⟩ | ⟨-, b1⟩
            · exact a1
            · exact absurd (b1.trans hs2.symm) hrs
          rw [G.adj_comm, newOld y hyo hyX i x hxi hty, nA hyo s, nB hyo s,
            Set.mem_singleton_iff]
          subst hs2
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨h2, rfl, h1⟩
            · exact Or.inr ⟨h2, rfl, h1⟩
          · rintro (⟨h1, -, h2⟩ | ⟨h1, -, h2⟩)
            · exact Or.inl ⟨h2, h1⟩
            · exact Or.inr ⟨h2, h1⟩
      intro r s hrs x hx y hy
      by_cases hxo : x ∈ hpV A C B
      · exact main r s hrs x hx y hy hxo
      · by_cases hyo : y ∈ hpV A C B
        · rw [G.adj_comm, main s r (Ne.symm hrs) y hy x hx hyo]; tauto
        · exact absurd (((nS hxo r).mp hx).1.trans ((nS hyo s).mp hy).1.symm) hrs
    · intro r v hv
      by_cases hvo : v ∈ hpV A C B
      · obtain ⟨i, hvi⟩ := hvo
        rcases (oS hvi r).mp hv with ⟨a1, b1⟩ | ⟨a1, b1⟩
        · obtain ⟨p, hp, hvp, x, hx, hxA⟩ := a1
          exact ⟨p, lift_rung hH hp (fun w hw => Or.inl ⟨ty_rung hH hr hp hx hxA w hw, b1⟩), hvp⟩
        · obtain ⟨p, hp, hvp, x, hx, hxA⟩ := a1
          exact ⟨p, lift_rung hH hp (fun w hw => Or.inr ⟨ny_rung hH hr hp hx hxA w hw, b1⟩), hvp⟩
      · obtain ⟨hr2, hvX⟩ := (nS hvo r).mp hv
        subst hr2
        refine ⟨q, ⟨hq, ⟨u, hqh, (nA hu 2).mpr ⟨rfl, rfl⟩⟩, ?_, ?_⟩, ?_⟩
        · obtain ⟨y, hy, hyq⟩ := hql
          refine ⟨y, hy, ?_⟩
          rcases hyq with hyE | ⟨i, hyB, hyB1⟩
          · exact (nB (hE y hyE) 2).mpr ⟨rfl, hyE⟩
          · refine (oB (subB i hyB) 2).mpr ⟨hyB, Or.inr ⟨?_, rfl⟩⟩
            rcases ty_cover hH hr (subB i hyB) with h | h
            · exact absurd ((ty_B hH hr hyB).mp h) hyB1
            · exact h
        · intro w hw
          have := hqint w hw
          exact (nC (hM w this) 2).mpr ⟨rfl, this⟩
        · rcases hvX with rfl | h | h
          · exact List.mem_of_mem_head? hqh
          · exact hqcov v (Or.inl h)
          · exact hqcov v (Or.inr h)
    · obtain ⟨a0, ha0⟩ := hne0
      obtain ⟨p, hp, hxp⟩ := exists_rung hH 0 (subA 0 (hA1 0 ha0))
      have hxh := (rung_mem hH hp hxp).1.mp (hA1 0 ha0)
      exact ⟨p, lift_rung hH hp (fun w hw => Or.inl ⟨ty_rung hH hr hp hxh ha0 w hw, rfl⟩),
        rungs_even hG hH 0 p hp⟩
  have hsub : hpV A C B ⊆ hpV As Cs Bs := by
    rintro v ⟨i, hv⟩
    rcases ty_cover hH hr hv with h | h
    · exact ⟨rowOf i, (oS hv _).mpr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨2, (oS hv _).mpr (Or.inr ⟨h, rfl⟩)⟩
  exact hu (hmax As Cs Bs hH' hsub ⟨2, (nS hu 2).mpr ⟨rfl, Or.inl rfl⟩⟩)
end Split2
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
structure FC [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A C B : Fin 3 → Set V)
    (F : Set V) (f : List V) : Prop where
  ctx : Ctx G A C B F
  noC : ∀ v ∈ hpV A C B, (∃ w ∈ F, G.Adj w v) → ∀ k, v ∉ C k
  ip : IsInducedPath G f
  span : ∀ v, v ∈ f ↔ v ∈ F
theorem ip_wrap {G : SimpleGraph V} {f : List V} (hf : IsInducedPath G f) {x y : V}
    (hxf' : x ∉ f) (hyf' : y ∉ f) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxf : ∀ v ∈ f, G.Adj x v ↔ f.head? = some v) (hyf : ∀ v ∈ f, G.Adj y v ↔ f.getLast? = some v) :
    IsInducedPath G (x :: (f ++ [y])) := by
  obtain ⟨f1, hf1⟩ := exists_head hf.1
  refine ip_cons (ip_append_single hf hyf' (fun v hv => by rw [G.adj_comm]; exact hyf v hv)) ?_ ?_
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hxf' h
    · exact hxy (List.mem_singleton.mp h)
  · intro v hv
    rw [head_append hf1]
    rcases List.mem_append.mp hv with h | h
    · rw [hxf v h, hf1]
    · rw [List.mem_singleton.mp h]
      refine ⟨fun h' => absurd h' hnxy, fun h' => ?_⟩
      have := List.mem_of_mem_head? hf1
      rw [Option.some_inj.mp h'] at this
      exact absurd this hyf'
section FCsym
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
  {f : List V}
theorem FC.swap (h : FC G A C B F f) : FC G B C A F f.reverse := by
  refine ⟨h.ctx.swap, ?_, ip_reverse h.ip, fun v => by rw [List.mem_reverse]; exact h.span v⟩
  rw [hpV_swap]; exact h.noC
theorem FC.perm (h : FC G A C B F f) (σ : Equiv.Perm (Fin 3)) :
    FC G (fun i => A (σ i)) (fun i => C (σ i)) (fun i => B (σ i)) F f := by
  refine ⟨h.ctx.perm σ, ?_, h.ip, h.span⟩
  rw [hpV_perm]
  intro v hv hatt k
  exact h.noC v hv hatt (σ k)
theorem FC.notin (h : FC G A C B F f) {v : V} (hv : v ∈ hpV A C B) : v ∉ f := fun hf =>
  h.ctx.disj v ((h.span v).mp hf) hv
theorem FC.mem (h : FC G A C B F f) {i : Fin 3} {v : V} (hv : v ∈ hpS A C B i) :
    v ∈ hpV A C B := ⟨i, hv⟩
theorem onlyHead (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) {k j : Fin 3} (hkj : k ≠ j) {v y : V} (hv : v ∈ A k)
    (hy : y ∈ B j) (hyn : G.Adj fn y) : ∀ w ∈ F, G.Adj w v → w = f1 := by
  intro w hw hwv
  have hH := h.ctx.hp
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((h.span w).mpr hw)
  have hpos : 0 < f.length := by omega
  have hfn : f[f.length - 1] = fn := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hn
    exact Option.some_inj.mp hn
  have hf1 : f[0] = f1 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h1
    exact Option.some_inj.mp h1
  have hnl : ¬ HLocal A C B {v, y} := nl_pair hH hkj (subA k hv) (subB j hy)
    (fun h' => Set.disjoint_left.mp (hH.2.1 j).2.1 h'.2 hy)
    (fun h' => Set.disjoint_left.mp (hH.2.1 k).2.1 hv h'.1)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
  have := seg_full h.ctx h.ip h.span ⟨k, subA k hv⟩ ⟨j, subB j hy⟩ hnl hm (by omega : f.length - 1 < f.length)
    hwv (by rw [hfn]; exact hyn)
  have hm0 : m = 0 := by
    have h2 := this.1
    have h3 := this.2
    rcases Nat.le_total m (f.length - 1) with h4 | h4
    · rw [min_eq_left h4] at h2; exact h2
    · rw [max_eq_left h4] at h3; rw [min_eq_right h4] at h2; omega
  subst hm0
  exact hf1
theorem onlyLast (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) {k i : Fin 3} (hki : k ≠ i) {v x : V} (hv : v ∈ B k)
    (hx : x ∈ A i) (hx1 : G.Adj f1 x) : ∀ w ∈ F, G.Adj w v → w = fn :=
  onlyHead h.swap (by rw [List.head?_reverse]; exact hn) (by rw [List.getLast?_reverse]; exact h1)
    hki hv hx hx1
theorem dich (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hev : Even f.length) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) {x y : V} (hx : x ∈ A i) (hy : y ∈ B j)
    (hxf : ∀ v ∈ f, G.Adj x v ↔ f.head? = some v) (hyf : ∀ v ∈ f, G.Adj y v ↔ f.getLast? = some v)
    {r : List V} (hr : IsRung G (A k) (C k) (B k) r) {a b : V} (ha : r.head? = some a)
    (hb : r.getLast? = some b) :
    (G.Adj f1 a ↔ ¬ G.Adj fn b) ∧
      ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a) ∨ (w = fn ∧ v = b) := by
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have hfn1 : G.Adj fn y := by
    rw [G.adj_comm, hyf fn (List.mem_of_getLast? hn)]; exact hn
  have hf1x : G.Adj f1 x := by
    rw [G.adj_comm, hxf f1 (List.mem_of_mem_head? h1)]; exact h1
  have edges : ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a) ∨ (w = fn ∧ v = b) := by
    intro w hw v hv hwv
    obtain ⟨hvA, hvB, hvC, hvS⟩ := rung_mem hH hr hv
    have hnC := h.noC v ⟨k, hvS⟩ ⟨w, hw, hwv⟩ k
    rcases hpS_mem.mp hvS with h' | h' | h'
    · left
      refine ⟨onlyHead h h1 hn hkj h' hy hfn1 w hw hwv, ?_⟩
      have := hvA.mp h'; rw [ha] at this; exact (Option.some_inj.mp this).symm
    · exact absurd h' hnC
    · right
      refine ⟨onlyLast h h1 hn hki h' hx hf1x w hw hwv, ?_⟩
      have := hvB.mp h'; rw [hb] at this; exact (Option.some_inj.mp this).symm
  have hrl := rung_len hH hr
  have hrodd := rungs_even hG hH k r hr
  have hfpos : 0 < f.length := List.length_pos_iff.mpr h.ip.1
  have hdisj : ∀ z ∈ f, z ∉ r.reverse := fun z hz hz' =>
    h.notin ⟨k, (rung_mem hH hr (List.mem_reverse.mp hz')).2.2.2⟩ hz
  refine ⟨⟨fun ha' hb' => ?_, fun hnb => ?_⟩, edges⟩
  · 
    have := hole_even hG h.ip (ip_reverse hr.1) hdisj (by
      intro w hw v hv
      rw [List.head?_reverse, List.getLast?_reverse, hb, ha, hn, h1]
      have hv' := List.mem_reverse.mp hv
      constructor
      · intro hwv
        rcases edges w ((h.span w).mp hw) v hv' hwv with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inr ⟨by rw [e1], by rw [e2]⟩
        · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · cases Option.some_inj.mp e1; cases Option.some_inj.mp e2; exact hb'
        · cases Option.some_inj.mp e1; cases Option.some_inj.mp e2; exact ha')
      (by simp; obtain ⟨t, ht⟩ := hev; omega)
    simp only [List.length_reverse] at this
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hrodd
    obtain ⟨u, hu⟩ := this
    omega
  · 
    by_contra hna
    have none : ∀ w ∈ F, ∀ v ∈ r, ¬ G.Adj w v := by
      intro w hw v hv hwv
      rcases edges w hw v hv hwv with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e1; subst e2; exact hna hwv
      · subst e1; subst e2; exact hnb hwv
    have hxS : x ∈ hpS A C B i := subA i hx
    have hyS : y ∈ hpS A C B j := subB j hy
    have hxy : x ≠ y := fun e => side_disj hH hij hxS (e ▸ hyS)
    have hnxy : ¬ G.Adj x y := by
      rw [hH.2.2.2.1 i j hij x hxS y hyS]
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact Set.disjoint_left.mp (hH.2.1 j).2.1 h' hy
      · exact Set.disjoint_left.mp (hH.2.1 i).2.1 hx h'
    have hL1 := ip_wrap h.ip (h.notin ⟨i, hxS⟩) (h.notin ⟨j, hyS⟩) hxy hnxy hxf hyf
    have hlast1 : (x :: (f ++ [y])).getLast? = some y := by
      rw [← List.cons_append, List.getLast?_append]; simp
    have := hole_even hG hL1 (ip_reverse hr.1) (by
      intro z hz hz'
      have hz'' := List.mem_reverse.mp hz'
      have hzS := (rung_mem hH hr hz'').2.2.2
      rcases List.mem_cons.mp hz with rfl | hz
      · exact side_disj hH hki.symm hxS hzS
      · rcases List.mem_append.mp hz with hz | hz
        · exact h.notin ⟨k, hzS⟩ hz
        · rw [List.mem_singleton.mp hz] at hzS; exact side_disj hH hkj.symm hyS hzS)
      (by
        intro z hz v hv
        have hv' := List.mem_reverse.mp hv
        obtain ⟨hvA, hvB, -, hvS⟩ := rung_mem hH hr hv'
        rw [List.head?_reverse, List.getLast?_reverse, hb, ha, hlast1]
        simp only [List.head?_cons, Option.some.injEq]
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [hH.2.2.2.1 i k (Ne.symm hki) z hxS v hvS, hvA, ha, Option.some_inj]
          constructor
          · rintro (⟨-, e⟩ | ⟨h', -⟩)
            · exact Or.inr ⟨rfl, e⟩
            · exact absurd h' (Set.disjoint_left.mp (hH.2.1 i).2.1 hx)
          · rintro (⟨e, -⟩ | ⟨-, e⟩)
            · exact absurd e (Ne.symm hxy)
            · exact Or.inl ⟨hx, e⟩
        · rcases List.mem_append.mp hz with hz | hz
          · have hzF := (h.span z).mp hz
            have hzx : z ≠ x := fun e => h.notin ⟨i, hxS⟩ (e ▸ hz)
            have hzy : z ≠ y := fun e => h.notin ⟨j, hyS⟩ (e ▸ hz)
            constructor
            · intro hzv; exact absurd hzv (none z hzF v hv')
            · rintro (⟨e, -⟩ | ⟨e, -⟩)
              · exact absurd e.symm hzy
              · exact absurd e.symm hzx
          · rw [List.mem_singleton.mp hz]
            rw [hH.2.2.2.1 j k (Ne.symm hkj) y hyS v hvS, hvB, hb, Option.some_inj]
            constructor
            · rintro (⟨h', -⟩ | ⟨-, e⟩)
              · exact absurd hy (Set.disjoint_left.mp (hH.2.1 j).2.1 h')
              · exact Or.inl ⟨rfl, e⟩
            · rintro (⟨-, e⟩ | ⟨e, -⟩)
              · exact Or.inr ⟨hy, e⟩
              · exact absurd e hxy)
      (by simp; omega)
    simp only [List.length_cons, List.length_append, List.length_singleton,
      List.length_reverse, List.length_nil] at this
    obtain ⟨t, ht⟩ := hev
    obtain ⟨s, hs⟩ := hrodd
    obtain ⟨u, hu⟩ := this
    omega
theorem evenA_complete (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hev : Even f.length)
    (hD : ∀ k r a b, IsRung G (A k) (C k) (B k) r → r.head? = some a → r.getLast? = some b →
      (G.Adj f1 a ↔ ¬ G.Adj fn b) ∧
        ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a) ∨ (w = fn ∧ v = b))
    {j1 j2 : Fin 3} (hj : j1 ≠ j2) (hn1 : ∃ a ∈ A j1, ¬ G.Adj f1 a)
    (hn2 : ∃ a ∈ A j2, ¬ G.Adj f1 a) :
    ∀ l, ∀ a' ∈ A l, G.Adj f1 a' → ∀ a'' ∈ A l, ¬ G.Adj f1 a'' → G.Adj a' a'' := by
  intro l a' ha' hfa' a'' ha'' hfa''
  by_contra hna
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have hf1F : f1 ∈ F := (h.span f1).mp (List.mem_of_mem_head? h1)
  have hfnF : fn ∈ F := (h.span fn).mp (List.mem_of_getLast? hn)
  obtain ⟨R, hR, ha''R⟩ := exists_rung hH l (subA l ha'')
  have hRh := (rung_mem hH hR ha''R).1.mp ha''
  obtain ⟨b'', hRl, hb''B⟩ := rung_last hR
  have hfb'' : G.Adj fn b'' := by
    by_contra hc; exact hfa'' ((hD l R a'' b'' hR hRh hRl).1.mpr hc)
  obtain ⟨p, hp, ha'p⟩ := exists_rung hH l (subA l ha')
  have hph := (rung_mem hH hp ha'p).1.mp ha'
  obtain ⟨j, hjl, a, haA, hfa⟩ : ∃ j, j ≠ l ∧ ∃ a ∈ A j, ¬ G.Adj f1 a := by
    by_cases h1l : j1 = l
    · subst h1l; exact ⟨j2, Ne.symm hj, hn2⟩
    · exact ⟨j1, h1l, hn1⟩
  obtain ⟨Ra, hRa, haRa⟩ := exists_rung hH j (subA j haA)
  have hRah := (rung_mem hH hRa haRa).1.mp haA
  obtain ⟨ba, hRal, hbaB⟩ := rung_last hRa
  have hr2 : ∀ q, IsRung G (A l) (C l) (B l) q → ∀ x y, q.head? = some x → q.getLast? = some y →
      (x ∈ {v | G.Adj f1 v} ↔ y ∈ {v | ¬ G.Adj fn v}) := fun q hq x y hx hy => (hD l q x y hq hx hy).1
  obtain ⟨hdisj, hedge⟩ := two_rungs hH hr2 hp hR hph hRh hfa' hfa''
  have hS : ∀ {v i}, v ∈ hpS A C B i → v ∉ f := fun hv => h.notin ⟨_, hv⟩
  have ha'S := subA (C := C) (B := B) l ha'
  have haS := subA (C := C) (B := B) j haA
  have haa' : G.Adj a a' := by
    rw [hH.2.2.2.1 j l hjl a haS a' ha'S]; exact Or.inl ⟨haA, ha'⟩
  have ha'f : ∀ v ∈ f, G.Adj a' v ↔ f.head? = some v := by
    intro v hv
    constructor
    · intro hav
      rcases (hD l p a' _ hp hph (rung_last hp).choose_spec.1).2 v ((h.span v).mp hv) a' ha'p
        (G.adj_symm hav) with ⟨e1, -⟩ | ⟨-, e2⟩
      · rw [e1]; exact h1
      · exact absurd ((rung_last hp).choose_spec.2) (by
          rw [← e2]; exact fun hB => Set.disjoint_left.mp (hH.2.1 l).2.1 ha' hB)
    · intro hv1; rw [h1] at hv1; cases Option.some_inj.mp hv1; exact G.adj_symm hfa'
  have haf : ∀ v ∈ f, ¬ G.Adj a v := by
    intro v hv hav
    rcases (hD j Ra a ba hRa hRah hRal).2 v ((h.span v).mp hv) a haRa (G.adj_symm hav) with
      ⟨e1, -⟩ | ⟨-, e2⟩
    · subst e1; exact hfa (G.adj_symm hav)
    · subst e2; exact Set.disjoint_left.mp (hH.2.1 j).2.1 haA hbaB
  have haa'ne : a ≠ a' := fun e => side_disj hH hjl haS (e ▸ ha'S)
  have hL1 : IsInducedPath G (a :: a' :: f) := by
    refine ip_cons (ip_cons h.ip (hS ha'S) ha'f) ?_ ?_
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact haa'ne e
      · exact hS haS hm
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp [haa']
      · simp only [List.head?_cons, Option.some.injEq]
        exact ⟨fun h' => absurd h' (haf v hv), fun e => absurd (e ▸ hv) (hS ha'S)⟩
  have hlast1 : (a :: a' :: f).getLast? = some fn := by
    have e : a :: a' :: f = [a, a'] ++ f := rfl
    rw [e, List.getLast?_append, hn]; rfl
  have hRS : ∀ v ∈ R, v ∈ hpS A C B l := fun v hv => (rung_mem hH hR hv).2.2.2
  have := hole_even hG hL1 (ip_reverse hR.1) (by
      intro z hz hz'
      have hzS := hRS z (List.mem_reverse.mp hz')
      rcases List.mem_cons.mp hz with rfl | hz
      · exact side_disj hH hjl haS hzS
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hdisj z ha'p (List.mem_reverse.mp hz')
        · exact hS hzS hz)
    (by
      intro z hz v hv
      have hv' := List.mem_reverse.mp hv
      obtain ⟨hvA, hvB, -, hvS⟩ := rung_mem hH hR hv'
      rw [List.head?_reverse, List.getLast?_reverse, hRl, hRh, hlast1]
      simp only [List.head?_cons, Option.some.injEq]
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hH.2.2.2.1 j l hjl z haS v hvS, hvA, hRh, Option.some_inj]
        have hzfn : z ≠ fn := fun e => hS haS (e ▸ List.mem_of_getLast? hn)
        constructor
        · rintro (⟨-, e⟩ | ⟨h', -⟩)
          · exact Or.inr ⟨rfl, e⟩
          · exact absurd h' (Set.disjoint_left.mp (hH.2.1 j).2.1 haA)
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · exact absurd e.symm hzfn
          · exact Or.inl ⟨haA, e⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · have hzfn : z ≠ fn := fun e => hS ha'S (e ▸ List.mem_of_getLast? hn)
          constructor
          · intro hzv
            rcases hedge z ha'p v hv' hzv with ⟨-, e⟩ | ⟨e, -⟩
            · rw [hRh] at e; cases Option.some_inj.mp e; exact absurd hzv hna
            · exact absurd ((rung_mem hH hp ha'p).2.1.mpr e)
                (fun hB => Set.disjoint_left.mp (hH.2.1 l).2.1 ha' hB)
          · rintro (⟨e, -⟩ | ⟨e, -⟩)
            · exact absurd e.symm hzfn
            · exact absurd e haa'ne
        · have hzF := (h.span z).mp hz
          have hza : z ≠ a := fun e => hS haS (e ▸ hz)
          constructor
          · intro hzv
            rcases (hD l R a'' b'' hR hRh hRl).2 z hzF v hv' hzv with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · subst e1; subst e2; exact absurd hzv hfa''
            · exact Or.inl ⟨e1.symm, e2.symm⟩
          · rintro (⟨e1, e2⟩ | ⟨e1, -⟩)
            · rw [← e1, ← e2]; exact hfb''
            · exact absurd e1.symm hza)
    (by simp; have := rung_len hH hR; omega)
  simp only [List.length_cons, List.length_reverse] at this
  obtain ⟨t, ht⟩ := hev
  obtain ⟨s, hs⟩ := rungs_even hG hH l R hR
  have hRl2 := rung_len hH hR
  obtain ⟨u, hu⟩ := this
  omega
end FCsym
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
theorem head_ne_last' {l : List V} (hnd : l.Nodup) (h2 : 2 ≤ l.length) {x z : V}
    (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (hnd.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega
section Even
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
  {f : List V}
theorem rung_through (hH : IsHyperprism G A C B) {i : Fin 3} {v : V} (hv : v ∈ hpS A C B i) :
    ∃ r a b, IsRung G (A i) (C i) (B i) r ∧ v ∈ r ∧ r.head? = some a ∧ r.getLast? = some b ∧
      a ∈ A i ∧ b ∈ B i := by
  obtain ⟨r, hr, hvr⟩ := exists_rung hH i hv
  obtain ⟨a, ha, haA⟩ := rung_head hr
  obtain ⟨b, hb, hbB⟩ := rung_last hr
  exact ⟨r, a, b, hr, hvr, ha, hb, haA, hbB⟩
theorem evenMain (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hev : Even f.length) {x1 x2 : V} (hx1 : x1 ∈ A 0)
    (hx2 : x2 ∈ B 1) (hxf : ∀ v ∈ f, G.Adj x1 v ↔ f.head? = some v)
    (hyf : ∀ v ∈ f, G.Adj x2 v ↔ f.getLast? = some v) {b2 : V} (hb2 : b2 ∈ B 2)
    (hfb2 : G.Adj fn b2) : False := by
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have hfpos : 0 < f.length := List.length_pos_iff.mpr h.ip.1
  have hf2 : 2 ≤ f.length := by obtain ⟨t, ht⟩ := hev; omega
  have hf1n : f1 ≠ fn := head_ne_last' h.ip.2.1 hf2 h1 hn
  have hf1F : f1 ∈ F := (h.span f1).mp (List.mem_of_mem_head? h1)
  have hfnF : fn ∈ F := (h.span fn).mp (List.mem_of_getLast? hn)
  have hf1x1 : G.Adj f1 x1 := by rw [G.adj_comm, hxf f1 (List.mem_of_mem_head? h1)]; exact h1
  have hfnx2 : G.Adj fn x2 := by rw [G.adj_comm, hyf fn (List.mem_of_getLast? hn)]; exact hn
  have hAB : ∀ {l : Fin 3} {v : V}, v ∈ A l → v ∉ B l := fun hA hB =>
    Set.disjoint_left.mp (hH.2.1 _).2.1 hA hB
  have D2 := fun r a b (hr : IsRung G (A 2) (C 2) (B 2) r) (ha : r.head? = some a)
    (hb : r.getLast? = some b) => dich h h1 hn hev (i := 0) (j := 1) (k := 2) (by decide)
      (by decide) (by decide) hx1 hx2 hxf hyf hr ha hb
  obtain ⟨r2, a2, b2', hr2, hb2r, ha2, hb2', ha2A, -⟩ := rung_through hH (subB (A := A) (C := C) 2 hb2)
  have hb2l : r2.getLast? = some b2 := (rung_mem hH hr2 hb2r).2.1.mp hb2
  have hb2f : ∀ v ∈ f, G.Adj b2 v ↔ f.getLast? = some v := by
    intro v hv
    constructor
    · intro hbv
      rcases (D2 r2 a2 b2 hr2 ha2 hb2l).2 v ((h.span v).mp hv) b2 hb2r (G.adj_symm hbv) with
        ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd hb2 (hAB (by rw [e]; exact ha2A))
      · rw [e]; exact hn
    · intro hv'; rw [hn] at hv'; cases Option.some_inj.mp hv'; exact G.adj_symm hfb2
  have D1 := fun r a b (hr : IsRung G (A 1) (C 1) (B 1) r) (ha : r.head? = some a)
    (hb : r.getLast? = some b) => dich h h1 hn hev (i := 0) (j := 2) (k := 1) (by decide)
      (by decide) (by decide) hx1 hb2 hxf hb2f hr ha hb
  by_cases hall : (∀ v ∈ B 1, G.Adj fn v) ∧ (∀ v ∈ B 2, G.Adj fn v)
  · 
    have side12 : ∀ l : Fin 3, l ≠ 0 → ∀ r a b, IsRung G (A l) (C l) (B l) r →
        r.head? = some a → r.getLast? = some b →
        ((G.Adj f1 a ↔ ¬ G.Adj fn b) ∧
          ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a) ∨ (w = fn ∧ v = b)) := by
      intro l hl r a b hr ha hb
      rcases fin3_12 l hl with rfl | rfl
      · exact D1 r a b hr ha hb
      · exact D2 r a b hr ha hb
    have hallB : ∀ l : Fin 3, l ≠ 0 → ∀ v ∈ B l, G.Adj fn v := by
      intro l hl v hv
      rcases fin3_12 l hl with rfl | rfl
      · exact hall.1 v hv
      · exact hall.2 v hv
    have hwF : ∀ w, w ∈ (∅ : Set V) ∨ w ∈ F \ {fn} ∨ w ∈ ({fn} : Set V) → w ∈ F := by
      rintro w (hw | hw | hw)
      · exact absurd hw (Set.notMem_empty w)
      · exact hw.1
      · rw [Set.mem_singleton_iff.mp hw]; exact hfnF
    apply extendK hH h.ctx.max 0 ∅ (F \ {fn}) {fn}
    · intro w hw; exact h.ctx.disj w (hwF w hw)
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
    · rw [Set.disjoint_singleton_right]; exact fun h' => h'.2 rfl
    · exact ⟨fn, Or.inr (Or.inr rfl)⟩
    · intro w hw l hl v hv
      have hwF' := hwF w hw
      obtain ⟨r, a, b, hr, hvr, ha, hb, haA, hbB⟩ := rung_through hH hv
      obtain ⟨hx, he⟩ := side12 l hl r a b hr ha hb
      simp only [Set.mem_empty_iff_false, false_and, Set.mem_singleton_iff, false_or]
      constructor
      · intro hwv
        rcases he w hwF' v hvr hwv with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1; subst e2
          exact absurd (hallB l hl b hbB) (hx.mp hwv)
        · exact ⟨e1, e2 ▸ hbB⟩
      · rintro ⟨rfl, hvB⟩; exact hallB l hl v hvB
    · intro w hw
      have hwF' := hwF w hw
      have hx1f : x1 ∉ f := h.notin ⟨0, subA 0 hx1⟩
      have hq := ip_cons h.ip hx1f hxf
      refine ⟨x1 :: f, ⟨hq, ⟨x1, rfl, Or.inl hx1⟩, ⟨fn, ?_, Or.inr rfl⟩, ?_⟩,
        List.mem_cons_of_mem _ ((h.span w).mpr hwF')⟩
      · rw [← List.singleton_append, List.getLast?_append, hn]; rfl
      · intro v hv
        have hl : (x1 :: f).getLast? = some fn := by
          rw [← List.singleton_append, List.getLast?_append, hn]; rfl
        rw [mem_interior hq.2.1, hl] at hv
        obtain ⟨hv1, hv2, hv3⟩ := hv
        rcases List.mem_cons.mp hv1 with e | hvf
        · exact absurd (by rw [e]; rfl) hv2
        · exact Or.inr ⟨(h.span v).mp hvf, fun e => hv3 (by rw [Set.mem_singleton_iff.mp e])⟩
  · 
    obtain ⟨k, hk0, a, haA, hfa, D⟩ : ∃ k : Fin 3, k ≠ 0 ∧ ∃ a ∈ A k, G.Adj f1 a ∧
        (∀ v ∈ f, G.Adj a v ↔ f.head? = some v) := by
      have : ∃ k : Fin 3, k ≠ 0 ∧ ∃ v ∈ B k, ¬ G.Adj fn v := by
        by_contra hc
        push Not at hc
        exact hall ⟨hc 1 (by decide), hc 2 (by decide)⟩
      obtain ⟨k, hk0, v, hvB, hfv⟩ := this
      obtain ⟨r, a, b, hr, hvr, ha, hb, haA, -⟩ := rung_through hH (subB (A := A) (C := C) k hvB)
      have hbv : b = v := by
        have := (rung_mem hH hr hvr).2.1.mp hvB; rw [hb] at this; exact Option.some_inj.mp this
      subst hbv
      have Dk : (G.Adj f1 a ↔ ¬ G.Adj fn b) ∧
          ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a) ∨ (w = fn ∧ v = b) := by
        rcases fin3_12 k hk0 with rfl | rfl
        · exact D1 r a b hr ha hb
        · exact D2 r a b hr ha hb
      have hfa := Dk.1.mpr hfv
      refine ⟨k, hk0, a, haA, hfa, fun v hv => ⟨fun hav => ?_, fun hv' => ?_⟩⟩
      · rcases Dk.2 v ((h.span v).mp hv) a (List.mem_of_mem_head? ha) (G.adj_symm hav) with
          ⟨e, -⟩ | ⟨-, e⟩
        · rw [e]; exact h1
        · exfalso; exact hAB haA (by rw [e]; exact hvB)
      · rw [h1] at hv'; cases Option.some_inj.mp hv'; exact G.adj_symm hfa
    have D0 := fun r a' b' (hr : IsRung G (A 0) (C 0) (B 0) r) (ha : r.head? = some a')
        (hb : r.getLast? = some b') =>
      show (G.Adj f1 a' ↔ ¬ G.Adj fn b') ∧
          ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a') ∨ (w = fn ∧ v = b') by
        rcases fin3_12 k hk0 with rfl | rfl
        · exact dich h h1 hn hev (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
            haA hb2 D hb2f hr ha hb
        · exact dich h h1 hn hev (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
            haA hx2 D hyf hr ha hb
    have hD : ∀ l r a b, IsRung G (A l) (C l) (B l) r → r.head? = some a →
        r.getLast? = some b → (G.Adj f1 a ↔ ¬ G.Adj fn b) ∧
          ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = f1 ∧ v = a) ∨ (w = fn ∧ v = b) := by
      intro l r a b hr ha hb
      fin_cases l
      · exact D0 r a b hr ha hb
      · exact D1 r a b hr ha hb
      · exact D2 r a b hr ha hb
    have nA : ∀ l : Fin 3, ∀ y ∈ B l, G.Adj fn y → ∃ a ∈ A l, ¬ G.Adj f1 a := by
      intro l y hy hfy
      obtain ⟨r, a, b, hr, hyr, ha, hb, haA, -⟩ := rung_through hH (subB (A := A) (C := C) l hy)
      have : b = y := by
        have := (rung_mem hH hr hyr).2.1.mp hy; rw [hb] at this; exact Option.some_inj.mp this
      subst this
      exact ⟨a, haA, fun h' => (hD l r a b hr ha hb).1.mp h' hfy⟩
    have hca := evenA_complete h h1 hn hev hD (j1 := 1) (j2 := 2) (by decide)
      (nA 1 x2 hx2 hfnx2) (nA 2 b2 hb2 hfb2)
    have hD' : ∀ l r a b, IsRung G (B l) (C l) (A l) r → r.head? = some a →
        r.getLast? = some b → (G.Adj fn a ↔ ¬ G.Adj f1 b) ∧
          ∀ w ∈ F, ∀ v ∈ r, G.Adj w v → (w = fn ∧ v = a) ∨ (w = f1 ∧ v = b) := by
      intro l r a b hr ha hb
      have := hD l r.reverse b a (rung_rev hr) (by rw [List.head?_reverse]; exact hb)
        (by rw [List.getLast?_reverse]; exact ha)
      refine ⟨by rw [this.1]; tauto, fun w hw v hv hwv => ?_⟩
      rcases this.2 w hw v (List.mem_reverse.mpr hv) hwv with e | e
      · exact Or.inr e
      · exact Or.inl e
    have nB : ∀ l : Fin 3, ∀ x ∈ A l, G.Adj f1 x → ∃ b ∈ B l, ¬ G.Adj fn b := by
      intro l x hx hfx
      obtain ⟨r, a, b, hr, hxr, ha, hb, -, hbB⟩ := rung_through hH (subA (C := C) (B := B) l hx)
      have : a = x := by
        have := (rung_mem hH hr hxr).1.mp hx; rw [ha] at this; exact Option.some_inj.mp this
      subst this
      exact ⟨b, hbB, (hD l r a b hr ha hb).1.mp hfx⟩
    have hcb' := evenA_complete h.swap (by rw [List.head?_reverse]; exact hn)
      (by rw [List.getLast?_reverse]; exact h1) (by rw [List.length_reverse]; exact hev) hD'
      (j1 := 0) (j2 := k) (Ne.symm hk0) (nB 0 x1 hx1 hf1x1) (nB k a haA hfa)
    have hx2f : x2 ∉ f := h.notin ⟨1, subB 1 hx2⟩
    have hq := ip_append_single h.ip hx2f (fun v hv => by rw [G.adj_comm]; exact hyf v hv)
    refine splitHP hG hH h.ctx.max (A1 := fun l => {v | v ∈ A l ∧ G.Adj f1 v})
      (B1 := fun l => {v | v ∈ B l ∧ ¬ G.Adj fn v})
      (fun l v hv => hv.1) (fun l v hv => hv.1) ?_ ?_ ?_ ⟨x1, hx1, hf1x1⟩ ?_ f1 (F \ {f1}) ∅
      (h.ctx.disj f1 hf1F) (fun w hw => h.ctx.disj w hw.1)
      (fun w hw => absurd hw (Set.notMem_empty w)) (fun h' => h'.2 rfl) (Set.notMem_empty f1)
      (fun w _ hw => absurd hw (Set.notMem_empty w)) ?_ ?_
      (fun w hw => absurd hw (Set.notMem_empty w)) (f ++ [x2]) hq
      (by simp only [List.length_append, List.length_singleton]; omega) (head_append h1)
      ⟨x2, last_append rfl, Or.inr ⟨1, hx2, fun h' => h'.2 hfnx2⟩⟩ ?_ ?_
    · intro l r hr x y hx hy
      have hxA := (rung_mem hH hr (List.mem_of_mem_head? hx)).1.mpr hx
      have hyB := (rung_mem hH hr (List.mem_of_getLast? hy)).2.1.mpr hy
      simp only [Set.mem_setOf_eq, hxA, hyB, true_and]
      exact (hD l r x y hr hx hy).1
    · intro l x hx y hy hy'
      exact hca l x hx.1 hx.2 y hy (fun h' => hy' ⟨hy, h'⟩)
    · intro l x hx y hy hy'
      have : G.Adj fn y := by by_contra hc; exact hy' ⟨hy, hc⟩
      exact G.adj_symm (hcb' l y hy this x hx.1 hx.2)
    · rcases fin3_12 k hk0 with rfl | rfl
      · exact Or.inl ⟨a, haA, hfa⟩
      · exact Or.inr ⟨a, haA, hfa⟩
    · intro l v hv
      obtain ⟨r, a', b', hr, hvr, ha, hb, -, -⟩ := rung_through hH hv
      constructor
      · intro hfv
        rcases (hD l r a' b' hr ha hb).2 f1 hf1F v hvr hfv with ⟨-, e⟩ | ⟨e, -⟩
        · subst e
          exact ⟨(rung_mem hH hr hvr).1.mpr ha, hfv⟩
        · exact absurd e hf1n
      · exact fun h' => h'.2
    · intro w hw l v hv hwv
      obtain ⟨r, a', b', hr, hvr, ha, hb, -, -⟩ := rung_through hH hv
      rcases (hD l r a' b' hr ha hb).2 w hw.1 v hvr hwv with ⟨e, -⟩ | ⟨e1, e2⟩
      · exact absurd (Set.mem_singleton_iff.mpr e) hw.2
      · subst e1; subst e2
        exact ⟨(rung_mem hH hr hvr).2.1.mpr hb, fun h' => h'.2 hwv⟩
    · intro v hv
      rw [mem_interior hq.2.1, head_append h1, last_append rfl] at hv
      obtain ⟨hv1, hv2, hv3⟩ := hv
      rcases List.mem_append.mp hv1 with hvf | hvx
      · exact ⟨(h.span v).mp hvf, fun e => hv2 (by rw [Set.mem_singleton_iff.mp e])⟩
      · exact absurd (by rw [List.mem_singleton.mp hvx]; simp) hv3
    · rintro w (hw | hw)
      · exact List.mem_append_left _ ((h.span w).mpr hw.1)
      · exact absurd hw (Set.notMem_empty w)
theorem evenCase (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hev : Even f.length) {x1 x2 : V} (hx1 : x1 ∈ A 0)
    (hx2 : x2 ∈ B 1) (hxf : ∀ v ∈ f, G.Adj x1 v ↔ f.head? = some v)
    (hyf : ∀ v ∈ f, G.Adj x2 v ↔ f.getLast? = some v) : False := by
  have hH := h.ctx.hp
  obtain ⟨v2, hv2⟩ := (hH.1 2).1
  obtain ⟨r, a, b, hr, -, ha, hb, haA, hbB⟩ := rung_through hH (subA (C := C) (B := B) 2 hv2)
  have D := dich h h1 hn hev (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    hx1 hx2 hxf hyf hr ha hb
  by_cases hfb : G.Adj fn b
  · exact evenMain h h1 hn hev hx1 hx2 hxf hyf hbB hfb
  · have hfa := D.1.mpr hfb
    set τ := Equiv.swap (0 : Fin 3) 1
    have h' := h.swap.perm τ
    have e0 : τ 0 = 1 := Equiv.swap_apply_left _ _
    have e1 : τ 1 = 0 := Equiv.swap_apply_right _ _
    have e2 : τ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    exact evenMain h' (by rw [List.head?_reverse]; exact hn) (by rw [List.getLast?_reverse]; exact h1)
      (by rw [List.length_reverse]; exact hev) (x1 := x2) (x2 := x1)
      (show x2 ∈ B (τ 0) by rw [e0]; exact hx2) (show x1 ∈ A (τ 1) by rw [e1]; exact hx1)
      (fun v hv => by rw [List.head?_reverse]; exact hyf v (List.mem_reverse.mp hv))
      (fun v hv => by rw [List.getLast?_reverse]; exact hxf v (List.mem_reverse.mp hv))
      (show a ∈ A (τ 2) by rw [e2]; exact haA) hfa
end Even
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
section Odd
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
  {f : List V}
theorem oddEnd (h : FC G A C B F f) (hodd : Odd f.length) {i j : Fin 3} (hij : i ≠ j) {x y : V}
    (hx : x ∈ A i) (hy : y ∈ B j) (hxf : ∀ v ∈ f, G.Adj x v ↔ f.head? = some v)
    (hyf : ∀ v ∈ f, G.Adj y v ↔ f.getLast? = some v) {r : List V}
    (hr : IsRung G (A i) (C i) (B i) r) (hrx : r.head? = some x) {b : V}
    (hb : r.getLast? = some b) : ∃ w ∈ F, G.Adj w b := by
  by_contra hnb
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have hrl := rung_len hH hr
  have hnd := hr.1.2.1
  have hx0 : r[0] = x := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hrx
    exact Option.some_inj.mp hrx
  have hxS : x ∈ hpS A C B i := subA i hx
  have hyS : y ∈ hpS A C B j := subB j hy
  have hxy : x ≠ y := fun e => side_disj hH hij hxS (e ▸ hyS)
  have hnxy : ¬ G.Adj x y := by
    rw [hH.2.2.2.1 i j hij x hxS y hyS]
    rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact Set.disjoint_left.mp (hH.2.1 j).2.1 h' hy
    · exact Set.disjoint_left.mp (hH.2.1 i).2.1 hx h'
  have hL1 := ip_wrap h.ip (h.notin ⟨i, hxS⟩) (h.notin ⟨j, hyS⟩) hxy hnxy hxf hyf
  have hlast1 : (x :: (f ++ [y])).getLast? = some y := by
    rw [← List.cons_append, List.getLast?_append]; simp
  have htip : IsInducedPath G (r.drop 1) := ip_drop hr.1 (by omega)
  have htl : (r.drop 1).getLast? = some b := by
    rw [List.getLast?_drop]; simp [show ¬ (r.length ≤ 1) by omega, hb]
  have hth : (r.drop 1).head? = some r[1] := by
    rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have hmem : ∀ v ∈ (r.drop 1), ∃ m, ∃ hm : m + 1 < r.length, v = r[m + 1] := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_drop] at hm
    exact ⟨m, by omega, by simp [List.getElem_drop, Nat.add_comm]⟩
  have none : ∀ w ∈ F, ∀ v ∈ (r.drop 1), ¬ G.Adj w v := by
    intro w hw v hv hwv
    have hvr : v ∈ r := List.mem_of_mem_drop hv
    obtain ⟨hvA, hvB, -, hvS⟩ := rung_mem hH hr hvr
    obtain ⟨m, hm, rfl⟩ := hmem v hv
    rcases hpS_mem.mp hvS with h' | h' | h'
    · have := hvA.mp h'
      rw [head_iff hnd] at this; omega
    · exact h.noC _ ⟨i, hvS⟩ ⟨w, hw, hwv⟩ i h'
    · have := hvB.mp h'
      rw [hb] at this
      exact hnb ⟨w, hw, by rw [Option.some_inj.mp this]; exact hwv⟩
  have := hole_even hG hL1 (ip_reverse htip) (by
      intro z hz hz'
      have hzt := List.mem_reverse.mp hz'
      have hzr : z ∈ r := List.mem_of_mem_drop hzt
      have hzS := (rung_mem hH hr hzr).2.2.2
      rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨m, hm, e⟩ := hmem z hzt
        rw [← hx0] at e
        have := (hnd.getElem_inj_iff).mp e
        omega
      · rcases List.mem_append.mp hz with hz | hz
        · exact h.notin ⟨i, hzS⟩ hz
        · rw [List.mem_singleton.mp hz] at hzS; exact side_disj hH hij hzS hyS)
    (by
      intro z hz v hv
      have hvt := List.mem_reverse.mp hv
      have hvr : v ∈ r := List.mem_of_mem_drop hvt
      obtain ⟨hvA, hvB, -, hvS⟩ := rung_mem hH hr hvr
      rw [List.head?_reverse, List.getLast?_reverse, htl, hth, hlast1]
      simp only [List.head?_cons, Option.some.injEq]
      obtain ⟨m, hm, rfl⟩ := hmem v hvt
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [← hx0]
        have := hr.1.2.2 ⟨0, by omega⟩ ⟨m + 1, hm⟩
        simp only [List.get_eq_getElem] at this
        rw [this]
        constructor
        · intro hh
          right; refine ⟨rfl, ?_⟩
          congr 1; omega
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · exact absurd (hx0 ▸ e).symm hxy
          · have := (hnd.getElem_inj_iff).mp e
            omega
      · rcases List.mem_append.mp hz with hz | hz
        · have hzF := (h.span z).mp hz
          have hzx : z ≠ x := fun e => h.notin ⟨i, hxS⟩ (e ▸ hz)
          have hzy : z ≠ y := fun e => h.notin ⟨j, hyS⟩ (e ▸ hz)
          constructor
          · intro hzv; exact absurd hzv (none z hzF _ hvt)
          · rintro (⟨e, -⟩ | ⟨e, -⟩)
            · exact absurd e.symm hzy
            · exact absurd e.symm hzx
        · rw [List.mem_singleton.mp hz]
          rw [hH.2.2.2.1 j i (Ne.symm hij) y hyS _ hvS, hvB, hb, Option.some_inj]
          constructor
          · rintro (⟨h', -⟩ | ⟨-, e⟩)
            · exact absurd hy (Set.disjoint_left.mp (hH.2.1 j).2.1 h')
            · exact Or.inl ⟨rfl, e⟩
          · rintro (⟨-, e⟩ | ⟨e, -⟩)
            · exact Or.inr ⟨hy, e⟩
            · exact absurd e hxy)
    (by simp; have := hodd; obtain ⟨s, hs⟩ := this; omega)
  simp only [List.length_cons, List.length_append, List.length_singleton,
    List.length_reverse, List.length_nil, List.length_drop] at this
  obtain ⟨s, hs⟩ := hodd
  obtain ⟨k, hk⟩ := rungs_even hG hH i r hr
  obtain ⟨u, hu⟩ := this
  omega
theorem oddEnds (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hodd : Odd f.length) {x2 a1 b0 : V} (hx2 : x2 ∈ B 1)
    (hyf : ∀ v ∈ f, G.Adj x2 v ↔ f.getLast? = some v) (ha1 : a1 ∈ A 1) (hb0 : b0 ∈ B 0)
    (ha1F : ∃ w ∈ F, G.Adj w a1) (hb0F : ∃ w ∈ F, G.Adj w b0) :
    (∀ w ∈ F, G.Adj w b0 ↔ w = fn) ∧ (∀ w ∈ F, G.Adj w a1 ↔ w = f1) := by
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have hfpos : 0 < f.length := List.length_pos_iff.mpr h.ip.1
  have hf0 : f[0] = f1 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hfpos] at h1
    exact Option.some_inj.mp h1
  have hfl : f[f.length - 1] = fn := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hn
    exact Option.some_inj.mp hn
  have hnl : ¬ HLocal A C B {a1, b0} := nl_pair hH (by decide : (1 : Fin 3) ≠ 0)
    (subA 1 ha1) (subB 0 hb0) (fun h' => Set.disjoint_left.mp (hH.2.1 0).2.1 h'.2 hb0)
    (fun h' => Set.disjoint_left.mp (hH.2.1 1).2.1 ha1 h'.1)
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
  have seg : ∀ m s (hm : m < f.length) (hs : s < f.length), G.Adj f[m] a1 → G.Adj f[s] b0 →
      min m s = 0 ∧ max m s + 1 = f.length := fun m s hm hs h1' h2' =>
    seg_full h.ctx h.ip h.span ⟨1, subA 1 ha1⟩ ⟨0, subB 0 hb0⟩ hnl hm hs h1' h2'
  have idx : ∀ w ∈ F, ∃ m, ∃ hm : m < f.length, f[m] = w := fun w hw =>
    List.getElem_of_mem ((h.span w).mpr hw)
  obtain ⟨wa, hwa, hwaa⟩ := ha1F
  obtain ⟨ma, hma, rfl⟩ := idx wa hwa
  obtain ⟨wb, hwb, hwbb⟩ := hb0F
  obtain ⟨mb, hmb, rfl⟩ := idx wb hwb
  have key : ∀ s (hs : s < f.length), G.Adj f[s] b0 → s + 1 = f.length := by
    by_contra hc
    push Not at hc
    obtain ⟨s, hs, hsb, hsl⟩ := hc
    have h2 := seg ma s hma hs hwaa hsb
    have hs0 : s = 0 := by
      rcases Nat.le_total ma s with h4 | h4
      · rw [max_eq_right h4] at h2; omega
      · rw [min_eq_right h4] at h2; exact h2.1
    subst hs0
    have hn2 : 2 ≤ f.length := by omega
    have hma' : ma + 1 = f.length := by
      have := h2.2; rw [max_eq_left (Nat.zero_le _)] at this; exact this
    have honly : ∀ v ∈ f, G.Adj b0 v ↔ f.head? = some v := by
      intro v hv
      obtain ⟨s', hs', rfl⟩ := List.getElem_of_mem hv
      rw [head_iff h.ip.2.1]
      constructor
      · intro hb
        have := seg ma s' hma hs' hwaa (G.adj_symm hb)
        rcases Nat.le_total ma s' with h4 | h4
        · rw [min_eq_left h4] at this; omega
        · rw [min_eq_right h4] at this; exact this.1
      · rintro rfl; exact G.adj_symm hsb
    have hx2b0 : G.Adj x2 b0 := by
      rw [hH.2.2.2.1 1 0 (by decide) x2 (subB 1 hx2) b0 (subB 0 hb0)]
      exact Or.inr ⟨hx2, hb0⟩
    have hx2ne : x2 ≠ b0 := fun e => side_disj hH (by decide : (1 : Fin 3) ≠ 0)
      (subB 1 hx2) (e ▸ subB 0 hb0)
    have hL2 : IsInducedPath G [x2, b0] := ip_cons (ip_single G b0) (by simpa using hx2ne)
      (by intro v hv; simp at hv; subst hv; simp [hx2b0])
    have := hole_even hG h.ip hL2 (by
        intro z hz hz'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with rfl | rfl
        · exact h.notin ⟨1, subB 1 hx2⟩ hz
        · exact h.notin ⟨0, subB 0 hb0⟩ hz)
      (by
        intro z hz v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq]
        rcases hv with rfl | rfl
        · rw [G.adj_comm, hyf z hz]
          constructor
          · intro e; exact Or.inl ⟨e, rfl⟩
          · rintro (⟨e, -⟩ | ⟨-, e⟩)
            · exact e
            · exact absurd e.symm hx2ne
        · rw [G.adj_comm, honly z hz]
          constructor
          · intro e; exact Or.inr ⟨e, rfl⟩
          · rintro (⟨-, e⟩ | ⟨e, -⟩)
            · exact absurd e hx2ne
            · exact e)
      (by simp; obtain ⟨k, hk⟩ := hodd; omega)
    simp only [List.length_cons, List.length_nil] at this
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨u, hu⟩ := this
    omega
  have hmb' := key mb hmb hwbb
  have keyA : ∀ m (hm : m < f.length), G.Adj f[m] a1 → m = 0 := by
    intro m hm hma1
    have := seg m mb hm hmb hma1 hwbb
    rcases Nat.le_total m mb with h4 | h4
    · rw [min_eq_left h4] at this; exact this.1
    · rw [min_eq_right h4, max_eq_left h4] at this; omega
  refine ⟨fun w hw => ⟨fun hwb' => ?_, fun e => ?_⟩, fun w hw => ⟨fun hwa' => ?_, fun e => ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ := idx w hw
    have := key s hs hwb'
    rw [← hfl]; congr 1; omega
  · subst e
    have : f[mb] = f[f.length - 1] := by congr 1; omega
    rw [← hfl, ← this]; exact hwbb
  · obtain ⟨s, hs, rfl⟩ := idx w hw
    have := keyA s hs hwa'
    subst this; exact hf0
  · subst e
    have := keyA ma hma hwaa
    subst this; rw [← hf0]; exact hwaa
theorem oddA_complete (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hodd : Odd f.length)
    (PA : ∀ k, ∀ v ∈ A k, ∀ w ∈ F, G.Adj w v → w = f1)
    (PB : ∀ k, ∀ v ∈ B k, ∀ w ∈ F, G.Adj w v → w = fn)
    (P2 : ∀ k r a b, IsRung G (A k) (C k) (B k) r → r.head? = some a → r.getLast? = some b →
      ((∃ w ∈ F, G.Adj w a) ↔ (∃ w ∈ F, G.Adj w b)))
    (hnA : ∀ l, ∃ j, j ≠ l ∧ ∃ a ∈ A j, ¬ ∃ w ∈ F, G.Adj w a)
    (hnB : ∀ l, ∃ t, t ≠ l ∧ ∃ b ∈ B t, ∃ w ∈ F, G.Adj w b) :
    ∀ l, ∀ a' ∈ A l, (∃ w ∈ F, G.Adj w a') → ∀ a'' ∈ A l, ¬ (∃ w ∈ F, G.Adj w a'') →
      G.Adj a' a'' := by
  intro l a' ha' hat' a'' ha'' hat''
  by_contra hna
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have headOnly : ∀ k, ∀ v ∈ A k, (∃ w ∈ F, G.Adj w v) →
      ∀ u ∈ f, G.Adj v u ↔ f.head? = some u := by
    intro k v hv hat u hu
    constructor
    · intro hvu; rw [PA k v hv u ((h.span u).mp hu) (G.adj_symm hvu)]; exact h1
    · intro e; rw [h1] at e; cases Option.some_inj.mp e
      obtain ⟨w, hw, hwv⟩ := hat
      rw [← PA k v hv w hw hwv]; exact G.adj_symm hwv
  have lastOnly : ∀ k, ∀ v ∈ B k, (∃ w ∈ F, G.Adj w v) →
      ∀ u ∈ f, G.Adj v u ↔ f.getLast? = some u := by
    intro k v hv hat u hu
    constructor
    · intro hvu; rw [PB k v hv u ((h.span u).mp hu) (G.adj_symm hvu)]; exact hn
    · intro e; rw [hn] at e; cases Option.some_inj.mp e
      obtain ⟨w, hw, hwv⟩ := hat
      rw [← PB k v hv w hw hwv]; exact G.adj_symm hwv
  obtain ⟨R, a0, b'', hR, ha''R, hRh, hRl, -, hb''B⟩ := rung_through hH (subA (C := C) (B := B) l ha'')
  have hRh' : R.head? = some a'' := (rung_mem hH hR ha''R).1.mp ha''
  rw [hRh] at hRh'; cases Option.some_inj.mp hRh'
  have hbu : ¬ ∃ w ∈ F, G.Adj w b'' := fun hb => hat'' ((P2 l R _ b'' hR hRh hRl).mpr hb)
  obtain ⟨p, a1, b1, hp, ha'p, hph, hpl, -, -⟩ := rung_through hH (subA (C := C) (B := B) l ha')
  have hph' : p.head? = some a' := (rung_mem hH hp ha'p).1.mp ha'
  rw [hph] at hph'; cases Option.some_inj.mp hph'
  have hr2 : ∀ q, IsRung G (A l) (C l) (B l) q → ∀ x y, q.head? = some x →
      q.getLast? = some y → (x ∈ {v | ∃ w ∈ F, G.Adj w v} ↔ y ∈ {v | ∃ w ∈ F, G.Adj w v}) :=
    fun q hq x y hx hy => P2 l q x y hq hx hy
  obtain ⟨hdisj, hedge⟩ := two_rungs hH hr2 hp hR hph hRh hat' hat''
  obtain ⟨j, hjl, a, haA, hau⟩ := hnA l
  obtain ⟨t, htl, b, hbB, hbt⟩ := hnB l
  have haS := subA (C := C) (B := B) j haA
  have hbS := subB (A := A) (C := C) t hbB
  have ha'S := subA (C := C) (B := B) l ha'
  have hS : ∀ {v i}, v ∈ hpS A C B i → v ∉ f := fun hv => h.notin ⟨_, hv⟩
  have hnab : ¬ G.Adj a b := by
    by_cases hjt : j = t
    · subst hjt
      intro hab
      obtain ⟨pa, xa, ya, hpa, hapa, hpah, hpal, -, -⟩ := rung_through hH haS
      obtain ⟨pb, xb, yb, hpb, hbpb, hpbh, hpbl, -, -⟩ := rung_through hH hbS
      have hpah' := (rung_mem hH hpa hapa).1.mp haA
      rw [hpah] at hpah'; cases Option.some_inj.mp hpah'
      have hpbl' := (rung_mem hH hpb hbpb).2.1.mp hbB
      rw [hpbl] at hpbl'; cases Option.some_inj.mp hpbl'
      have hxb : ∃ w ∈ F, G.Adj w xb := (P2 j pb xb _ hpb hpbh hpbl).mpr hbt
      have hr2j : ∀ q, IsRung G (A j) (C j) (B j) q → ∀ x y, q.head? = some x →
          q.getLast? = some y → (x ∈ {v | ∃ w ∈ F, G.Adj w v} ↔
            y ∈ {v | ∃ w ∈ F, G.Adj w v}) := fun q hq x y hx hy => P2 j q x y hq hx hy
      rcases (two_rungs hH hr2j hpb hpa hpbh hpah hxb hau).2 _ hbpb _ hapa (G.adj_symm hab) with
        ⟨e1, -⟩ | ⟨-, e2⟩
      · have := (rung_mem hH hpb hbpb).1.mpr e1
        exact Set.disjoint_left.mp (hH.2.1 _).2.1 this hbB
      · have := (rung_mem hH hpa hapa).2.1.mpr e2
        exact Set.disjoint_left.mp (hH.2.1 _).2.1 haA this
    · rw [hH.2.2.2.1 j t hjt a haS b hbS]
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact Set.disjoint_left.mp (hH.2.1 t).2.1 h' hbB
      · exact Set.disjoint_left.mp (hH.2.1 j).2.1 haA h'
  have haa' : G.Adj a a' := by
    rw [hH.2.2.2.1 j l hjl a haS a' ha'S]; exact Or.inl ⟨haA, ha'⟩
  have hab_ne : a ≠ b := by
    intro e
    by_cases hjt : j = t
    · subst hjt; exact Set.disjoint_left.mp (hH.2.1 j).2.1 haA (by rw [e]; exact hbB)
    · exact side_disj hH hjt haS (by rw [e]; exact hbS)
  have ha'b : ¬ G.Adj a' b := by
    rw [hH.2.2.2.1 l t (Ne.symm htl) a' ha'S b hbS]
    rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact Set.disjoint_left.mp (hH.2.1 t).2.1 h' hbB
    · exact Set.disjoint_left.mp (hH.2.1 l).2.1 ha' h'
  have ha'bne : a' ≠ b := fun e => side_disj hH (Ne.symm htl) ha'S (e ▸ hbS)
  have haa'ne : a ≠ a' := fun e => side_disj hH hjl haS (e ▸ ha'S)
  have hfb := ip_append_single h.ip (hS hbS) (fun v hv => by
    rw [G.adj_comm]; exact lastOnly t b hbB hbt v hv)
  have hf1 : (f ++ [b]).head? = some f1 := head_append h1
  have hL0 : IsInducedPath G (a' :: (f ++ [b])) := by
    refine ip_cons hfb ?_ ?_
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hS ha'S hm
      · exact ha'bne (List.mem_singleton.mp hm)
    · intro v hv
      rw [hf1]
      rcases List.mem_append.mp hv with hv | hv
      · rw [headOnly l a' ha' hat' v hv, h1]
      · rw [List.mem_singleton.mp hv]
        refine ⟨fun h' => absurd h' ha'b, fun e => ?_⟩
        have := List.mem_of_mem_head? h1
        rw [Option.some_inj.mp e] at this
        exact absurd this (hS hbS)
  have hL1 : IsInducedPath G (a :: a' :: (f ++ [b])) := by
    refine ip_cons hL0 ?_ ?_
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact haa'ne e
      · rcases List.mem_append.mp hm with hm | hm
        · exact hS haS hm
        · exact hab_ne (List.mem_singleton.mp hm)
    · intro v hv
      simp only [List.head?_cons, Option.some.injEq]
      rcases List.mem_cons.mp hv with rfl | hv
      · simp [haa']
      · rcases List.mem_append.mp hv with hv | hv
        · constructor
          · intro hav; exact absurd ⟨v, (h.span v).mp hv, G.adj_symm hav⟩ hau
          · intro e; exact absurd (e ▸ hv) (hS ha'S)
        · rw [List.mem_singleton.mp hv]
          exact ⟨fun h' => absurd h' hnab, fun e => absurd e ha'bne⟩
  have hlast1 : (a :: a' :: (f ++ [b])).getLast? = some b := by
    have e : a :: a' :: (f ++ [b]) = [a, a'] ++ f ++ [b] := by simp
    rw [e, List.getLast?_append]; rfl
  have hRS : ∀ v ∈ R, v ∈ hpS A C B l := fun v hv => (rung_mem hH hR hv).2.2.2
  have none : ∀ w ∈ F, ∀ v ∈ R, ¬ G.Adj w v := by
    intro w hw v hv hwv
    obtain ⟨hvA, hvB, -, hvS⟩ := rung_mem hH hR hv
    rcases hpS_mem.mp hvS with h' | h' | h'
    · have := hvA.mp h'; rw [hRh] at this; cases Option.some_inj.mp this
      exact hat'' ⟨w, hw, hwv⟩
    · exact h.noC _ ⟨l, hvS⟩ ⟨w, hw, hwv⟩ l h'
    · have := hvB.mp h'; rw [hRl] at this; cases Option.some_inj.mp this
      exact hbu ⟨w, hw, hwv⟩
  have := hole_even hG hL1 (ip_reverse hR.1) (by
      intro z hz hz'
      have hzR := List.mem_reverse.mp hz'
      have hzS := hRS z hzR
      rcases List.mem_cons.mp hz with rfl | hz
      · exact side_disj hH hjl haS hzS
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hdisj z ha'p hzR
        · rcases List.mem_append.mp hz with hz | hz
          · exact hS hzS hz
          · rw [List.mem_singleton.mp hz] at hzS; exact side_disj hH htl hbS hzS)
    (by
      intro z hz v hv
      have hvR := List.mem_reverse.mp hv
      obtain ⟨hvA, hvB, -, hvS⟩ := rung_mem hH hR hvR
      rw [List.head?_reverse, List.getLast?_reverse, hRl, hRh, hlast1]
      simp only [List.head?_cons, Option.some.injEq]
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hH.2.2.2.1 j l hjl z haS v hvS, hvA, hRh, Option.some_inj]
        constructor
        · rintro (⟨-, e⟩ | ⟨h', -⟩)
          · exact Or.inr ⟨rfl, e⟩
          · exact absurd h' (Set.disjoint_left.mp (hH.2.1 j).2.1 haA)
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · exact absurd e.symm hab_ne
          · exact Or.inl ⟨haA, e⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · constructor
          · intro hzv
            rcases hedge z ha'p v hvR hzv with ⟨-, e⟩ | ⟨e, -⟩
            · rw [hRh] at e; cases Option.some_inj.mp e; exact absurd hzv hna
            · exact absurd ((rung_mem hH hp ha'p).2.1.mpr e)
                (fun hB => Set.disjoint_left.mp (hH.2.1 l).2.1 ha' hB)
          · rintro (⟨e, -⟩ | ⟨e, -⟩)
            · exact absurd e.symm ha'bne
            · exact absurd e haa'ne
        · rcases List.mem_append.mp hz with hz | hz
          · have hzF := (h.span z).mp hz
            have hza : z ≠ a := fun e => hS haS (e ▸ hz)
            have hzb : z ≠ b := fun e => hS hbS (e ▸ hz)
            constructor
            · intro hzv; exact absurd hzv (none z hzF v hvR)
            · rintro (⟨e, -⟩ | ⟨e, -⟩)
              · exact absurd e.symm hzb
              · exact absurd e.symm hza
          · rw [List.mem_singleton.mp hz]
            rw [hH.2.2.2.1 t l htl b hbS v hvS, hvB, hRl, Option.some_inj]
            constructor
            · rintro (⟨h', -⟩ | ⟨-, e⟩)
              · exact absurd hbB (Set.disjoint_left.mp (hH.2.1 t).2.1 h')
              · exact Or.inl ⟨rfl, e⟩
            · rintro (⟨-, e⟩ | ⟨e, -⟩)
              · exact Or.inr ⟨hbB, e⟩
              · exact absurd e hab_ne)
    (by simp; have := rung_len hH hR; omega)
  simp only [List.length_cons, List.length_append, List.length_singleton,
    List.length_reverse, List.length_nil] at this
  obtain ⟨s, hs⟩ := hodd
  obtain ⟨k, hk⟩ := rungs_even hG hH l R hR
  have hRl2 := rung_len hH hR
  obtain ⟨u, hu⟩ := this
  omega
end Odd
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
section OddCase
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
  {f : List V}
theorem headOnly (h : FC G A C B F f) {f1 : V} (h1 : f.head? = some f1) {v : V}
    (PA : ∀ w ∈ F, G.Adj w v → w = f1) (hat : ∃ w ∈ F, G.Adj w v) :
    ∀ u ∈ f, G.Adj v u ↔ f.head? = some u := by
  obtain ⟨w, hw, hwv⟩ := hat
  have e := PA w hw hwv
  intro u hu
  constructor
  · intro hvu; rw [PA u ((h.span u).mp hu) (G.adj_symm hvu)]; exact h1
  · intro hu'
    rw [h1] at hu'
    rw [← Option.some_inj.mp hu', ← e]
    exact G.adj_symm hwv
theorem lastOnly (h : FC G A C B F f) {fn : V} (hn : f.getLast? = some fn) {v : V}
    (PB : ∀ w ∈ F, G.Adj w v → w = fn) (hat : ∃ w ∈ F, G.Adj w v) :
    ∀ u ∈ f, G.Adj v u ↔ f.getLast? = some u := by
  intro u hu
  have := headOnly h.swap (by rw [List.head?_reverse]; exact hn) PB hat u (List.mem_reverse.mpr hu)
  rwa [List.head?_reverse] at this
theorem oddCase (h : FC G A C B F f) {f1 fn : V} (h1 : f.head? = some f1)
    (hn : f.getLast? = some fn) (hodd : Odd f.length) {x1 x2 : V} (hx1 : x1 ∈ A 0)
    (hx2 : x2 ∈ B 1) (hxf : ∀ v ∈ f, G.Adj x1 v ↔ f.head? = some v)
    (hyf : ∀ v ∈ f, G.Adj x2 v ↔ f.getLast? = some v) : False := by
  have hH := h.ctx.hp
  have hG := h.ctx.berge
  have hfpos : 0 < f.length := List.length_pos_iff.mpr h.ip.1
  have hf1F : f1 ∈ F := (h.span f1).mp (List.mem_of_mem_head? h1)
  have hfnF : fn ∈ F := (h.span fn).mp (List.mem_of_getLast? hn)
  have hf1x1 : G.Adj f1 x1 := by rw [G.adj_comm, hxf f1 (List.mem_of_mem_head? h1)]; exact h1
  have hfnx2 : G.Adj fn x2 := by rw [G.adj_comm, hyf fn (List.mem_of_getLast? hn)]; exact hn
  obtain ⟨r0, a0, b0, hr0, hx1r, -, hb0, -, hb0B⟩ :=
    rung_through hH (subA (C := C) (B := B) 0 hx1)
  have ha0x : r0.head? = some x1 := (rung_mem hH hr0 hx1r).1.mp hx1
  obtain ⟨r1, a1, b1, hr1, hx2r, ha1, -, ha1A, -⟩ :=
    rung_through hH (subB (A := A) (C := C) 1 hx2)
  have hb1x : r1.getLast? = some x2 := (rung_mem hH hr1 hx2r).2.1.mp hx2
  have hb0F : ∃ w ∈ F, G.Adj w b0 :=
    oddEnd h hodd (i := 0) (j := 1) (by decide) hx1 hx2 hxf hyf hr0 ha0x hb0
  have ha1F : ∃ w ∈ F, G.Adj w a1 :=
    oddEnd h.swap (by rw [List.length_reverse]; exact hodd) (i := 1) (j := 0) (by decide)
      hx2 hx1
      (fun v hv => by rw [List.head?_reverse]; exact hyf v (List.mem_reverse.mp hv))
      (fun v hv => by rw [List.getLast?_reverse]; exact hxf v (List.mem_reverse.mp hv))
      (rung_rev hr1) (by rw [List.head?_reverse]; exact hb1x)
      (by rw [List.getLast?_reverse]; exact ha1)
  obtain ⟨Eb0, Ea1⟩ := oddEnds h h1 hn hodd hx2 hyf ha1A hb0B ha1F hb0F
  have hfnb0 : G.Adj fn b0 := (Eb0 fn hfnF).mpr rfl
  have hf1a1 : G.Adj f1 a1 := (Ea1 f1 hf1F).mpr rfl
  have PA : ∀ k, ∀ v ∈ A k, ∀ w ∈ F, G.Adj w v → w = f1 := by
    intro k v hv
    by_cases hk : k = 1
    · subst hk; exact onlyHead h h1 hn (j := 0) (by decide) hv hb0B hfnb0
    · exact onlyHead h h1 hn hk hv hx2 hfnx2
  have PB : ∀ k, ∀ v ∈ B k, ∀ w ∈ F, G.Adj w v → w = fn := by
    intro k v hv
    by_cases hk : k = 0
    · subst hk; exact onlyLast h h1 hn (i := 1) (by decide) hv ha1A hf1a1
    · exact onlyLast h h1 hn hk hv hx1 hf1x1
  have hb0f := lastOnly h hn (PB 0 b0 hb0B) hb0F
  have ha1f := headOnly h h1 (PA 1 a1 ha1A) ha1F
  have P2 : ∀ k r a b, IsRung G (A k) (C k) (B k) r → r.head? = some a →
      r.getLast? = some b → ((∃ w ∈ F, G.Adj w a) ↔ (∃ w ∈ F, G.Adj w b)) := by
    intro k r a b hr ha hb
    have haA : a ∈ A k := (rung_mem hH hr (List.mem_of_mem_head? ha)).1.mpr ha
    have hbB : b ∈ B k := (rung_mem hH hr (List.mem_of_getLast? hb)).2.1.mpr hb
    constructor
    · intro hat
      have hao := headOnly h h1 (PA k a haA) hat
      by_cases hk : k = 1
      · subst hk
        exact oddEnd h hodd (j := 0) (by decide) haA hb0B hao hb0f hr ha hb
      · exact oddEnd h hodd hk haA hx2 hao hyf hr ha hb
    · intro hat
      have hbo := lastOnly h hn (PB k b hbB) hat
      have hbo' : ∀ v ∈ f.reverse, G.Adj b v ↔ f.reverse.head? = some v := fun v hv => by
        rw [List.head?_reverse]; exact hbo v (List.mem_reverse.mp hv)
      have hrr := rung_rev hr
      have hrh : r.reverse.head? = some b := by rw [List.head?_reverse]; exact hb
      have hrl : r.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact ha
      have hodd' : Odd f.reverse.length := by rw [List.length_reverse]; exact hodd
      by_cases hk : k = 0
      · subst hk
        exact oddEnd h.swap hodd' (j := 1) (by decide) hbB ha1A hbo'
          (fun v hv => by rw [List.getLast?_reverse]; exact ha1f v (List.mem_reverse.mp hv))
          hrr hrh hrl
      · exact oddEnd h.swap hodd' hk hbB hx1 hbo'
          (fun v hv => by rw [List.getLast?_reverse]; exact hxf v (List.mem_reverse.mp hv))
          hrr hrh hrl
  have hf3 : 3 ≤ f.length := by
    by_contra hlt
    have hl1 : f.length = 1 := by obtain ⟨t, ht⟩ := hodd; omega
    have e1n : f1 = fn := by
      obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp hl1
      rw [hg] at h1 hn
      simp only [List.head?_cons, List.getLast?_singleton, Option.some_inj] at h1 hn
      rw [← h1, ← hn]
    rw [← e1n] at hfnb0 hfnx2
    obtain ⟨v2, hv2⟩ := (hH.1 2).1
    obtain ⟨r2, a2, b2, hr2, -, ha2, hb2, -, -⟩ := rung_through hH (subA (C := C) (B := B) 2 hv2)
    have hR : ∀ i, IsRung G (A i) (C i) (B i) (![r0, r1, r2] i) := by
      intro i; fin_cases i <;> assumption
    have haR : ∀ i, (![r0, r1, r2] i).head? = some (![x1, a1, a2] i) := by
      intro i; fin_cases i <;> assumption
    have hbR : ∀ i, (![r0, r1, r2] i).getLast? = some (![b0, x2, b2] i) := by
      intro i; fin_cases i <;> assumption
    apply h.ctx.nbsp
    refine lemma_10_5 G hG _ _ _ (rung_prism hH _ hR) haR hbR h.ctx.nk4
      (fun i => rungs_even hG hH i _ (hR i)) f1
      ⟨⟨0, 1, by decide, ?_, ?_⟩, ⟨0, 1, by decide, ?_, ?_⟩⟩
    · exact hf1x1
    · exact hf1a1
    · exact hfnb0
    · exact hfnx2
  have hf1n : f1 ≠ fn := head_ne_last' h.ip.2.1 (by omega) h1 hn
  have hS : ∀ {i : Fin 3} {v : V}, v ∈ hpS A C B i → (∃ w ∈ F, G.Adj w v) →
      v ∈ A i ∨ v ∈ B i := by
    intro i v hv hat
    rcases hpS_mem.mp hv with h' | h' | h'
    · exact Or.inl h'
    · exact absurd h' (h.noC v ⟨i, hv⟩ hat i)
    · exact Or.inr h'
  have adjF1 : ∀ i, ∀ v ∈ hpS A C B i, G.Adj f1 v ↔ (v ∈ A i ∧ ∃ w ∈ F, G.Adj w v) := by
    intro i v hv
    constructor
    · intro hfv
      rcases hS hv ⟨f1, hf1F, hfv⟩ with h' | h'
      · exact ⟨h', f1, hf1F, hfv⟩
      · exact absurd (PB i v h' f1 hf1F hfv) hf1n
    · rintro ⟨hvA, w, hw, hwv⟩
      rw [← PA i v hvA w hw hwv]; exact hwv
  have adjFn : ∀ i, ∀ v ∈ hpS A C B i, G.Adj fn v ↔ (v ∈ B i ∧ ∃ w ∈ F, G.Adj w v) := by
    intro i v hv
    constructor
    · intro hfv
      rcases hS hv ⟨fn, hfnF, hfv⟩ with h' | h'
      · exact absurd (PA i v h' fn hfnF hfv) (Ne.symm hf1n)
      · exact ⟨h', fn, hfnF, hfv⟩
    · rintro ⟨hvB, w, hw, hwv⟩
      rw [← PB i v hvB w hw hwv]; exact hwv
  have adjM : ∀ w ∈ F, w ≠ f1 → w ≠ fn → ∀ i, ∀ v ∈ hpS A C B i, ¬ G.Adj w v := by
    intro w hw h1' hn' i v hv hwv
    rcases hS hv ⟨w, hw, hwv⟩ with h' | h'
    · exact h1' (PA i v h' w hw hwv)
    · exact hn' (PB i v h' w hw hwv)
  have hM1 : ∀ {w : V}, w ∈ F \ {f1, fn} → w ≠ f1 := fun hw e =>
    hw.2 (by rw [e]; exact Set.mem_insert _ _)
  have hMn : ∀ {w : V}, w ∈ F \ {f1, fn} → w ≠ fn := fun hw e =>
    hw.2 (by rw [e]; exact Set.mem_insert_of_mem _ rfl)
  have hnA : ∀ l, ∃ j, j ≠ l ∧ ∃ a ∈ A j, ¬ ∃ w ∈ F, G.Adj w a := by
    intro m
    by_contra hc
    have hc' : ∀ j, j ≠ m → ∀ a ∈ A j, ∃ w ∈ F, G.Adj w a := fun j hj a ha => by
      by_contra hna; exact hc ⟨j, hj, a, ha, hna⟩
    have hcB : ∀ j, j ≠ m → ∀ b ∈ B j, ∃ w ∈ F, G.Adj w b := by
      intro j hj b hb
      obtain ⟨r, a, b', hr, hbr, ha, -, haA, -⟩ := rung_through hH (subB (A := A) (C := C) j hb)
      have : r.getLast? = some b := (rung_mem hH hr hbr).2.1.mp hb
      exact (P2 j r a b hr ha this).mp (hc' j hj a haA)
    have hwF : ∀ w, w ∈ ({f1} : Set V) ∨ w ∈ F \ {f1, fn} ∨ w ∈ ({fn} : Set V) → w ∈ F := by
      rintro w (hw | hw | hw)
      · rw [Set.mem_singleton_iff.mp hw]; exact hf1F
      · exact hw.1
      · rw [Set.mem_singleton_iff.mp hw]; exact hfnF
    apply extendK hH h.ctx.max m {f1} (F \ {f1, fn}) {fn}
    · intro w hw; exact h.ctx.disj w (hwF w hw)
    · exact Set.disjoint_singleton_left.mpr (fun h' => h'.2 (Set.mem_insert _ _))
    · exact Set.disjoint_singleton.mpr hf1n
    · exact Set.disjoint_singleton_right.mpr (fun h' => h'.2 (Set.mem_insert_of_mem _ rfl))
    · exact ⟨f1, Or.inl rfl⟩
    · rintro w (hw | hw | hw) l hl v hv
      · rw [Set.mem_singleton_iff.mp hw, adjF1 l v hv]
        simp only [Set.mem_singleton_iff, true_and, hf1n, false_and, or_false]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hc' l hl v h'⟩⟩
      · simp only [Set.mem_singleton_iff, hM1 hw, hMn hw, false_and, or_self, iff_false]
        exact adjM w hw.1 (hM1 hw) (hMn hw) l v hv
      · rw [Set.mem_singleton_iff.mp hw, adjFn l v hv]
        simp only [Set.mem_singleton_iff, true_and, Ne.symm hf1n, false_and, false_or]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', hcB l hl v h'⟩⟩
    · intro w hw
      refine ⟨f, ⟨h.ip, ⟨f1, h1, Or.inr rfl⟩, ⟨fn, hn, Or.inr rfl⟩, ?_⟩,
        (h.span w).mpr (hwF w hw)⟩
      intro v hv
      rw [mem_interior h.ip.2.1, h1, hn] at hv
      obtain ⟨hv1, hv2, hv3⟩ := hv
      refine Or.inr ⟨(h.span v).mp hv1, ?_⟩
      rintro (e | e)
      · exact hv2 (by rw [e])
      · exact hv3 (by rw [Set.mem_singleton_iff.mp e])
  have hnB : ∀ l, ∃ t, t ≠ l ∧ ∃ b ∈ B t, ∃ w ∈ F, G.Adj w b := by
    intro l
    by_cases hl : l = 0
    · exact ⟨1, by rw [hl]; decide, x2, hx2, fn, hfnF, hfnx2⟩
    · exact ⟨0, Ne.symm hl, b0, hb0B, hb0F⟩
  have hca := oddA_complete h h1 hn hodd PA PB P2 hnA hnB
  have P2' : ∀ k r a b, IsRung G (B k) (C k) (A k) r → r.head? = some a →
      r.getLast? = some b → ((∃ w ∈ F, G.Adj w a) ↔ (∃ w ∈ F, G.Adj w b)) := by
    intro k r a b hr ha hb
    exact (P2 k r.reverse b a (rung_rev hr) (by rw [List.head?_reverse]; exact hb)
      (by rw [List.getLast?_reverse]; exact ha)).symm
  have hnA' : ∀ l, ∃ j, j ≠ l ∧ ∃ b ∈ B j, ¬ ∃ w ∈ F, G.Adj w b := by
    intro l
    obtain ⟨j, hj, a, haA, hna⟩ := hnA l
    obtain ⟨r, a', b, hr, har, -, hb, -, hbB⟩ := rung_through hH (subA (C := C) (B := B) j haA)
    have : r.head? = some a := (rung_mem hH hr har).1.mp haA
    exact ⟨j, hj, b, hbB, fun hb' => hna ((P2 j r a b hr this hb).mpr hb')⟩
  have hnB' : ∀ l, ∃ t, t ≠ l ∧ ∃ a ∈ A t, ∃ w ∈ F, G.Adj w a := by
    intro l
    by_cases hl : l = 0
    · exact ⟨1, by rw [hl]; decide, a1, ha1A, ha1F⟩
    · exact ⟨0, Ne.symm hl, x1, hx1, f1, hf1F, hf1x1⟩
  have hcb := oddA_complete h.swap (by rw [List.head?_reverse]; exact hn)
    (by rw [List.getLast?_reverse]; exact h1) (by rw [List.length_reverse]; exact hodd)
    PB PA P2' hnA' hnB'
  refine splitHP hG hH h.ctx.max (A1 := fun l => {v | v ∈ A l ∧ ∃ w ∈ F, G.Adj w v})
    (B1 := fun l => {v | v ∈ B l ∧ ∃ w ∈ F, G.Adj w v})
    (fun l v hv => hv.1) (fun l v hv => hv.1) ?_ ?_ ?_ ⟨x1, hx1, f1, hf1F, hf1x1⟩
    (Or.inl ⟨a1, ha1A, ha1F⟩) f1 (F \ {f1, fn}) {fn}
    (h.ctx.disj f1 hf1F) (fun w hw => h.ctx.disj w hw.1)
    (fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact h.ctx.disj fn hfnF)
    (fun h' => h'.2 (Set.mem_insert _ _)) (fun h' => hf1n (Set.mem_singleton_iff.mp h'))
    (fun w hw h' => hMn hw (Set.mem_singleton_iff.mp h'))
    ?_ ?_ ?_ f h.ip hf3 h1 ⟨fn, hn, Or.inl rfl⟩ ?_ ?_
  · intro l r hr x y hx hy
    have hxA := (rung_mem hH hr (List.mem_of_mem_head? hx)).1.mpr hx
    have hyB := (rung_mem hH hr (List.mem_of_getLast? hy)).2.1.mpr hy
    simp only [Set.mem_setOf_eq, hxA, hyB, true_and]
    exact P2 l r x y hr hx hy
  · intro l x hx y hy hy'
    exact hca l x hx.1 hx.2 y hy (fun h' => hy' ⟨hy, h'⟩)
  · intro l x hx y hy hy'
    exact hcb l x hx.1 hx.2 y hy (fun h' => hy' ⟨hy, h'⟩)
  · intro l v hv; exact adjF1 l v hv
  · intro w hw l v hv hwv
    exact absurd hwv (adjM w hw.1 (hM1 hw) (hMn hw) l v hv)
  · intro w hw l v hv
    rw [Set.mem_singleton_iff.mp hw]; exact adjFn l v hv
  · intro v hv
    rw [mem_interior h.ip.2.1, h1, hn] at hv
    obtain ⟨hv1, hv2, hv3⟩ := hv
    refine ⟨(h.span v).mp hv1, ?_⟩
    rintro (e | e)
    · exact hv2 (by rw [e])
    · exact hv3 (by rw [Set.mem_singleton_iff.mp e])
  · rintro w (hw | hw)
    · exact (h.span w).mpr hw.1
    · rw [Set.mem_singleton_iff.mp hw]; exact List.mem_of_getLast? hn
end OddCase
end SPGT.S10D
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10D
variable {V : Type*}
theorem perm_exists : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
  decide
section Final
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Fin 3 → Set V} {F : Set V}
theorem caseB (hc : Ctx G A C B F)
    (hnoC : ∀ v ∈ hpV A C B, (∃ w ∈ F, G.Adj w v) → ∀ k, v ∉ C k)
    {i j : Fin 3} (hij : i ≠ j) {x1 x2 : V} (hx1 : x1 ∈ A i) (hx2 : x2 ∈ B j)
    (hx1F : ∃ w ∈ F, G.Adj w x1) (hx2F : ∃ w ∈ F, G.Adj w x2) : False := by
  have hH := hc.hp
  obtain ⟨w1, hw1, hw1x⟩ := hx1F
  obtain ⟨w2, hw2, hw2x⟩ := hx2F
  obtain ⟨f, hf, hfF, hxf, hyf⟩ := path_between hc.conn (x1 := x1) (x2 := x2)
    ⟨w1, hw1, G.adj_symm hw1x⟩ ⟨w2, hw2, G.adj_symm hw2x⟩
  obtain ⟨f1, h1⟩ := exists_head hf.1
  obtain ⟨fn, hn⟩ := exists_last hf.1
  have hx1S := subA (C := C) (B := B) i hx1
  have hx2S := subB (A := A) (C := C) j hx2
  have span := fill hc hf hfF ⟨i, hx1S⟩ ⟨j, hx2S⟩
    ⟨f1, List.mem_of_mem_head? h1, G.adj_symm ((hxf f1 (List.mem_of_mem_head? h1)).mpr h1)⟩
    ⟨fn, List.mem_of_getLast? hn, G.adj_symm ((hyf fn (List.mem_of_getLast? hn)).mpr hn)⟩
    (nl_pair hH hij hx1S hx2S (fun h' => Set.disjoint_left.mp (hH.2.1 j).2.1 h'.2 hx2)
      (fun h' => Set.disjoint_left.mp (hH.2.1 i).2.1 hx1 h'.1) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ rfl))
  have hFC : FC G A C B F f := ⟨hc, hnoC, hf, span⟩
  obtain ⟨σ, e0, e1⟩ := perm_exists i j hij
  have h' := hFC.perm σ
  have hx1' : x1 ∈ A (σ 0) := by rw [e0]; exact hx1
  have hx2' : x2 ∈ B (σ 1) := by rw [e1]; exact hx2
  rcases Nat.even_or_odd f.length with hev | hodd
  · exact evenCase h' h1 hn hev hx1' hx2' hxf hyf
  · exact oddCase h' h1 hn hodd hx1' hx2' hxf hyf
theorem find_pair (hH : IsHyperprism G A C B) {X : Set V} (hXs : X ⊆ hpV A C B)
    (hnoC : ∀ v ∈ X, ∀ k, v ∉ C k) (hnl : ¬ HLocal A C B X) :
    ∃ i j, i ≠ j ∧ ∃ x1 ∈ A i, x1 ∈ X ∧ ∃ x2 ∈ B j, x2 ∈ X := by
  have side : ∀ v ∈ X, ∃ k, v ∈ A k ∨ v ∈ B k := by
    intro v hv
    obtain ⟨k, hk⟩ := hXs hv
    rcases hpS_mem.mp hk with h' | h' | h'
    · exact ⟨k, Or.inl h'⟩
    · exact absurd h' (hnoC v hv k)
    · exact ⟨k, Or.inr h'⟩
  have nA : ¬ X ⊆ {v | ∃ i, v ∈ A i} := fun h' => hnl (Or.inr (Or.inl h'))
  have nB : ¬ X ⊆ {v | ∃ i, v ∈ B i} := fun h' => hnl (Or.inr (Or.inr h'))
  obtain ⟨y, hyX, hyA⟩ := Set.not_subset.mp nA
  obtain ⟨x, hxX, hxB⟩ := Set.not_subset.mp nB
  obtain ⟨k, hk⟩ := side y hyX
  have hyB : y ∈ B k := hk.resolve_left (fun h' => hyA ⟨k, h'⟩)
  obtain ⟨l, hl⟩ := side x hxX
  have hxA : x ∈ A l := hl.resolve_right (fun h' => hxB ⟨l, h'⟩)
  by_cases hlk : l = k
  · subst hlk
    have nS : ¬ X ⊆ hpS A C B l := fun h' => hnl (Or.inl ⟨l, h'⟩)
    obtain ⟨z, hzX, hzS⟩ := Set.not_subset.mp nS
    obtain ⟨m, hm⟩ := side z hzX
    have hml : m ≠ l := by
      rintro rfl
      rcases hm with h' | h'
      · exact hzS (subA (C := C) (B := B) m h')
      · exact hzS (subB (A := A) (C := C) m h')
    rcases hm with h' | h'
    · exact ⟨m, l, hml, z, h', hzX, y, hyB, hyX⟩
    · exact ⟨l, m, Ne.symm hml, x, hxA, hxX, z, h', hzX⟩
  · exact ⟨l, k, hlk, x, hxA, hxX, y, hyB, hyX⟩
theorem caseCmain (hc : Ctx G A C B F) {i : Fin 3} {x1 : V} (hx1C : x1 ∈ C i)
    (hx1F : ∃ w ∈ F, G.Adj w x1) : False := by
  have hH := hc.hp
  have hx1S : x1 ∈ hpS A C B i := subC (A := A) (B := B) i hx1C
  have nS : ¬ attach G (hpV A C B) F ⊆ hpS A C B i := fun h' => hc.nonloc (Or.inl ⟨i, h'⟩)
  obtain ⟨x2, ⟨⟨j, hx2S⟩, hx2F⟩, hx2i⟩ := Set.not_subset.mp nS
  have hij : i ≠ j := by rintro rfl; exact hx2i hx2S
  obtain ⟨σ, e0, e1⟩ := perm_exists i j hij
  have hc' := hc.perm σ
  have hH' := hc'.hp
  have hx1C' : x1 ∈ C (σ 0) := by rw [e0]; exact hx1C
  have hx2S' : x2 ∈ hpS (fun k => A (σ k)) (fun k => C (σ k)) (fun k => B (σ k)) 1 := by
    show x2 ∈ hpS A C B (σ 1)
    rw [e1]; exact hx2S
  obtain ⟨r0, hr0, hx1r⟩ := exists_rung hH' 0 (hpS_mem.mpr (Or.inr (Or.inl hx1C')))
  obtain ⟨r1, hr1, hx2r⟩ := exists_rung hH' 1 hx2S'
  obtain ⟨v2, hv2⟩ := (hH'.1 2).1
  obtain ⟨r2, hr2, -⟩ := exists_rung hH' 2 (hpS_mem.mpr (Or.inl hv2))
  have hR : ∀ k, IsRung G (A (σ k)) (C (σ k)) (B (σ k)) (![r0, r1, r2] k) := by
    intro k; fin_cases k <;> assumption
  rcases caseC_pre hc' hR hx1r hx1C' hx1F hx2r hx2F with ⟨a, ha, haF⟩ | ⟨b, hb, hbF⟩
  · have ha' : r1.head? = some a := ha
    have haA := (rung_mem hH' hr1 (List.mem_of_mem_head? ha')).1.mpr ha'
    exact caseC hc' hx1C' hx1F haA haF
  · have hb' : r1.getLast? = some b := hb
    have hbB := (rung_mem hH' hr1 (List.mem_of_getLast? hb')).2.1.mpr hb'
    exact caseC hc'.swap hx1C' hx1F hbB hbF
end Final
theorem main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hnd : ¬ AppearsK4Nondegenerate G) (A C B : Fin 3 → Set V)
    (hH : IsHyperprism G A C B)
    (hmax : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
      hpV A' C' B' ⊆ hpV A C B) :
    AdmitsBalancedSkewPartition G ∨
      ∀ F : Set V, IsConnectedSet G F → (∀ v ∈ F, v ∉ hpV A C B) →
        HLocal A C B (attach G (hpV A C B) F) := by
  by_cases hbsp : AdmitsBalancedSkewPartition G
  · exact Or.inl hbsp
  refine Or.inr ?_
  by_contra hcon
  have hex : ∃ n, ∃ F : Set V, (IsConnectedSet G F ∧ (∀ v ∈ F, v ∉ hpV A C B) ∧
      ¬ HLocal A C B (attach G (hpV A C B) F)) ∧ F.ncard = n := by
    by_contra hne
    apply hcon
    intro F h1 h2
    by_contra h3
    exact hne ⟨_, F, ⟨h1, h2, h3⟩, rfl⟩
  classical
  obtain ⟨F, ⟨hFc, hFd, hFl⟩, hFn⟩ := Nat.find_spec hex
  have hmin : ∀ F' ⊆ F, IsConnectedSet G F' → ¬ HLocal A C B (attach G (hpV A C B) F') →
      F' = F := by
    intro F' hF' hc' hl
    have := Nat.find_min' hex ⟨F', ⟨hc', fun v hv => hFd v (hF' hv), hl⟩, rfl⟩
    exact Set.eq_of_subset_of_ncard_le hF' (by omega) (Set.toFinite F)
  have hc : Ctx G A C B F := ⟨hG, hnd, hbsp, hH, hmax, hFc, hFd, hFl, hmin⟩
  by_cases hC : ∃ x ∈ hpV A C B, (∃ w ∈ F, G.Adj w x) ∧ ∃ k, x ∈ C k
  · obtain ⟨x, -, hxF, k, hxC⟩ := hC
    exact caseCmain hc hxC hxF
  · have hnoC : ∀ v ∈ hpV A C B, (∃ w ∈ F, G.Adj w v) → ∀ k, v ∉ C k :=
      fun v hv hat k hk => hC ⟨v, hv, hat, k, hk⟩
    obtain ⟨i, j, hij, x1, hx1, hx1X, x2, hx2, hx2X⟩ :=
      find_pair hH (X := attach G (hpV A C B) F) (fun v hv => hv.1)
        (fun v hv k => hnoC v hv.1 hv.2 k) hFl
    exact caseB hc hnoC hij hx1 hx2 hx1X.2 hx2X.2
end SPGT.S10D
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hnd : ¬ AppearsK4Nondegenerate G) (A C B : Fin 3 → Set V)
    (hH : IsHyperprism G A C B)
    (hmax : ∀ A' C' B', IsHyperprism G A' C' B' → hpV A C B ⊆ hpV A' C' B' →
      hpV A' C' B' ⊆ hpV A C B) :
    AdmitsBalancedSkewPartition G ∨
      ∀ F : Set V, IsConnectedSet G F → (∀ v ∈ F, v ∉ hpV A C B) →
        HLocal A C B (attach G (hpV A C B) F) :=
  SPGT.S10D.main G hG hnd A C B hH hmax
