-- Prove2me | solution 1 for SPGT.S10.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:00:32.247653+00:00
-- url     : https://prove2.me/submissions/b7487038-7e4a-43e7-aa98-2a0a8dc61f5f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity

open StrongPerfectGraph.Main SPGT SPGT.S10

namespace SPGT.S10H
variable {V : Type*}

theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp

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

theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_mem_head? h

theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h

theorem mem_dropLast_iff {l : List V} {x z : V} (hnd : l.Nodup) (hz : l.getLast? = some z) :
    x ∈ l.dropLast ↔ x ∈ l ∧ x ≠ z := by
  have hne : l ≠ [] := by rintro rfl; simp at hz
  have hl := List.dropLast_append_getLast hne
  have hz' : l.getLast hne = z := by
    rw [List.getLast?_eq_some_getLast hne] at hz; exact Option.some_inj.mp hz
  constructor
  · intro hx
    refine ⟨List.dropLast_subset _ hx, ?_⟩
    rintro rfl
    rw [← hl, List.nodup_append] at hnd
    exact hnd.2.2 _ hx _ (by simp [hz']) rfl
  · rintro ⟨hx, hxz⟩
    rw [← hl] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hx
    · exact absurd (hx.trans hz') hxz

theorem head_ne_last {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length)
    {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (h.2.1.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega

theorem head_last_nadj {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l)
    (h3 : 3 ≤ l.length) {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) :
    ¬ G.Adj x z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  have := h.2.2 ⟨0, by omega⟩ ⟨l.length - 1, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [← Option.some_inj.mp hx, ← Option.some_inj.mp hz, this]
  omega

theorem pr_adj {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i)) {i j : Fin 3}
    (hij : i ≠ j) {x y : V} (hx : x ∈ R i) (hy : y ∈ R j) :
    G.Adj x y ↔ (x = a i ∧ y = a j) ∨ (x = b i ∧ y = b j) := by
  rw [hR.2.2 i j hij x hx y hy, ha i, ha j, hb i, hb j]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem pr_disj {G : SimpleGraph V} {R : Fin 3 → List V} (hR : IsPrism G R) {i j : Fin 3}
    (hij : i ≠ j) {x : V} (hx : x ∈ R i) : x ∉ R j := hR.2.1 i j hij x hx

theorem l24 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (v : V)
    (Q0 Q1 Q2 : List V) (h0 h1 h2 : V)
    (p0 : IsInducedPath G Q0) (p1 : IsInducedPath G Q1) (p2 : IsInducedPath G Q2)
    (e0 : Q0.head? = some h0) (e1 : Q1.head? = some h1) (e2 : Q2.head? = some h2)
    (d01 : ∀ x ∈ Q0, x ∉ Q1) (d02 : ∀ x ∈ Q0, x ∉ Q2) (d12 : ∀ x ∈ Q1, x ∉ Q2)
    (c01 : ∀ x ∈ Q0, ∀ y ∈ Q1, (G.Adj x y ↔ x = h0 ∧ y = h1))
    (c02 : ∀ x ∈ Q0, ∀ y ∈ Q2, (G.Adj x y ↔ x = h0 ∧ y = h2))
    (c12 : ∀ x ∈ Q1, ∀ y ∈ Q2, (G.Adj x y ↔ x = h1 ∧ y = h2))
    (v0 : ∃ x ∈ Q0, G.Adj v x) (v1 : ∃ x ∈ Q1, G.Adj v x) (v2 : ∃ x ∈ Q2, G.Adj v x) :
    (G.Adj v h0 ∧ G.Adj v h1) ∨ (G.Adj v h0 ∧ G.Adj v h2) ∨ (G.Adj v h1 ∧ G.Adj v h2) := by
  have := SPGT.Tools.lemma_2_4 G hG v ![h0, h1, h2] ![Q0, Q1, Q2]
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
    (by
      intro i j hij x hx hx'
      fin_cases i <;> fin_cases j <;> simp at hij hx hx'
      · exact d01 x hx hx'
      · exact d02 x hx hx'
      · exact d01 x hx' hx
      · exact d12 x hx hx'
      · exact d02 x hx' hx
      · exact d12 x hx' hx)
    (by
      intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
      · exact c01 x hx y hy
      · exact c02 x hx y hy
      · rw [G.adj_comm, c01 y hy x hx, and_comm]
      · exact c12 x hx y hy
      · rw [G.adj_comm, c02 y hy x hx, and_comm]
      · rw [G.adj_comm, c12 y hy x hx, and_comm])
    (by intro i; fin_cases i <;> assumption)
  obtain ⟨i, j, hij, hi, hj⟩ := this
  fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> tauto

theorem list_apex {G : SimpleGraph V} (hG : IsBerge G) {L : List V} (hL : IsInducedPath G L)
    (h3 : 3 ≤ L.length) {x z : V} (hx : L.head? = some x) (hz : L.getLast? = some z) {v : V}
    (hv : v ∉ L) (hadj : ∀ w ∈ L, (G.Adj v w ↔ w = x ∨ w = z)) : Even (L.length - 1) := by
  have hIP := SPGT.RR.IP_of_isInducedPath hL x
  have hmem : ∀ t, t ≤ L.length - 1 → L.getD t x ∈ L := by
    intro t ht
    rw [SPGT.RR.getD_eq_getElem' x (by omega)]
    exact List.getElem_mem _
  have hq0 : L.getD 0 x = x := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := 0) x (by omega)
    rw [← List.head?_eq_getElem?, hx] at this
    exact (Option.some_inj.mp this).symm
  have hql : L.getD (L.length - 1) x = z := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := L.length - 1) x (by omega)
    rw [← List.getLast?_eq_getElem?, hz] at this
    exact (Option.some_inj.mp this).symm
  refine SPGT.RR.apex_even hG.1 hIP (by omega) v ?_ ?_ ?_ ?_
  · intro t ht h
    exact hv (h ▸ hmem t ht)
  · rw [hq0, hadj x (by rw [← hq0]; exact hmem 0 (by omega))]
    exact Or.inl rfl
  · rw [hql, hadj z (by rw [← hql]; exact hmem _ le_rfl)]
    exact Or.inr rfl
  · intro t h0 hl hA
    rw [hadj _ (hmem t (by omega))] at hA
    rcases hA with hA | hA
    · have := hIP.inj t 0 (by omega) (by omega) (hA.trans hq0.symm)
      omega
    · have := hIP.inj t _ (by omega) le_rfl (hA.trans hql.symm)
      omega

theorem getLast?_cons_of {l : List V} {w z : V} (h : l.getLast? = some z) :
    (w :: l).getLast? = some z := by
  simp [List.getLast?_cons, h]

theorem core74 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (heven : ∀ i, Even ((R i).length - 1) ∧ 3 ≤ (R i).length)
    (R' : Fin 3 → List V) (a' : V) (hR' : IsPrism G R') (e1 : R' 1 = R 1) (e2 : R' 2 = R 2)
    (ha' : (R' 0).head? = some a') (hb' : (R' 0).getLast? = some (b 0))
    (y : V) (hyb : ∃ p q, p ≠ q ∧ G.Adj y (b p) ∧ G.Adj y (b q))
    (y0 : G.Adj y (a 0)) (y1 : G.Adj y (a 1)) (y2 : ¬ G.Adj y (a 2)) (ya' : ¬ G.Adj y a') :
    False := by
  -- the new prism
  set a'' : Fin 3 → V := ![a', a 1, a 2] with ha''
  have hA'' : ∀ i, (R' i).head? = some (a'' i) := by
    intro i; fin_cases i
    · exact ha'
    · simp [ha'', e1, ha 1]
    · simp [ha'', e2, ha 2]
  have hB'' : ∀ i, (R' i).getLast? = some (b i) := by
    intro i; fin_cases i
    · exact hb'
    · simp [e1, hb 1]
    · simp [e2, hb 2]
  set P' := R' 0 with hP'
  have hP'ip : IsInducedPath G P' := (hR'.1 0).1
  have hP'2 : 2 ≤ P'.length := (hR'.1 0).2
  have hP'nd : P'.Nodup := hP'ip.2.1
  have hP'even : Even (P'.length - 1) := by
    have := (SPGT.Tools.prism_parity G hG R' hR' 0 1).mpr (by rw [e1]; exact (heven 1).1)
    exact this
  have hP'3 : 3 ≤ P'.length := by
    obtain ⟨k, hk⟩ := hP'even; omega
  have ha'mem : a' ∈ P' := mem_of_head ha'
  have hb0mem : b 0 ∈ P' := mem_of_last hb'
  have ha'b0 : a' ≠ b 0 := head_ne_last hP'ip hP'2 ha' hb'
  -- membership facts
  have amem : ∀ i, a i ∈ R i := fun i => mem_of_head (ha i)
  have bmem : ∀ i, b i ∈ R i := fun i => mem_of_last (hb i)
  have abnadj : ∀ i, ¬ G.Adj (a i) (b i) := fun i =>
    head_last_nadj (hR.1 i).1 (heven i).2 (ha i) (hb i)
  have abne : ∀ i, a i ≠ b i := fun i => head_ne_last (hR.1 i).1 (hR.1 i).2 (ha i) (hb i)
  -- adjacency between the new path and R 1, R 2
  have adjP1 : ∀ x ∈ P', ∀ z ∈ R 1, (G.Adj x z ↔ (x = a' ∧ z = a 1) ∨ (x = b 0 ∧ z = b 1)) := by
    intro x hx z hz
    have := pr_adj hR' hA'' hB'' (i := 0) (j := 1) (by decide) hx (by rw [e1]; exact hz)
    simpa [ha''] using this
  have adjP2 : ∀ x ∈ P', ∀ z ∈ R 2, (G.Adj x z ↔ (x = a' ∧ z = a 2) ∨ (x = b 0 ∧ z = b 2)) := by
    intro x hx z hz
    have := pr_adj hR' hA'' hB'' (i := 0) (j := 2) (by decide) hx (by rw [e2]; exact hz)
    simpa [ha''] using this
  have disjP1 : ∀ x ∈ P', x ∉ R 1 := fun x hx => by
    have := pr_disj hR' (i := 0) (j := 1) (by decide) hx; rwa [e1] at this
  have disjP2 : ∀ x ∈ P', x ∉ R 2 := fun x hx => by
    have := pr_disj hR' (i := 0) (j := 2) (by decide) hx; rwa [e2] at this
  have adj12 : ∀ x ∈ R 1, ∀ z ∈ R 2, (G.Adj x z ↔ (x = a 1 ∧ z = a 2) ∨ (x = b 1 ∧ z = b 2)) :=
    fun x hx z hz => pr_adj hR ha hb (by decide) hx hz
  have disj12 : ∀ x ∈ R 1, x ∉ R 2 := fun x hx => pr_disj hR (by decide) hx
  -- y is not on P'
  have yP' : y ∉ P' := by
    intro hy
    have h := (adjP1 y hy (a 1) (amem 1)).mp y1
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact y2 ((adjP2 _ hy (a 2) (amem 2)).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact abne 1 h
  -- one of b 1, b 2 is adjacent to y
  have yb12 : G.Adj y (b 1) ∨ G.Adj y (b 2) := by
    obtain ⟨p, q, hpq, hp, hq⟩ := hyb
    fin_cases p <;> fin_cases q <;> simp at hpq hp hq ⊢ <;> tauto
  have dl1 := fun x => mem_dropLast_iff (x := x) hP'nd hb'
  -- Step A: no interior vertex of P' is adjacent to y
  have stepA : ∀ x ∈ P', x ≠ a' → x ≠ b 0 → ¬ G.Adj y x := by
    intro x hx hxa hxb hyx
    have hxd : x ∈ P'.dropLast := (dl1 x).mpr ⟨hx, hxb⟩
    have Q0ip : IsInducedPath G P'.dropLast := ip_dropLast hP'ip hP'2
    have Q0h : P'.dropLast.head? = some a' := by
      rw [List.head?_dropLast, if_pos (by omega)]
      exact ha'
    rcases yb12 with yb | yb
    · -- Q2 = R 2 ++ [b 1]
      have Q2ip : IsInducedPath G (R 2 ++ [b 1]) := by
        refine ip_append_single (hR.1 2).1 (fun h => disj12 _ (bmem 1) h) ?_
        intro x hx
        rw [G.adj_comm, adj12 _ (bmem 1) _ hx, hb 2]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
          · exact absurd h.symm (abne 1)
          · rfl
        · intro h; exact Or.inr ⟨rfl, (Option.some_inj.mp h).symm⟩
      have := l24 G hG y P'.dropLast [a 1] (R 2 ++ [b 1]) a' (a 1) (a 2) Q0ip (ip_single G _)
        Q2ip Q0h rfl (by simp [ha 2])
        (by
          intro x hx
          simp only [List.mem_singleton]
          rintro rfl
          exact disjP1 _ (List.dropLast_subset _ hx) (amem 1))
        (by
          intro x hx h
          have hx' := List.dropLast_subset _ hx
          simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact disjP2 _ hx' h
          · exact disjP1 _ hx' (bmem 1))
        (by
          intro x hx h
          simp only [List.mem_singleton] at hx
          subst hx
          simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact disj12 _ (amem 1) h
          · exact abne 1 h)
        (by
          intro x hx z hz
          simp only [List.mem_singleton] at hz
          subst hz
          have hxb' := ((dl1 x).mp hx).2
          rw [adjP1 x (List.dropLast_subset _ hx) _ (amem 1)]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hxb'
          · intro h; exact Or.inl h)
        (by
          intro x hx z hz
          have hx' := List.dropLast_subset _ hx
          have hxb' := ((dl1 x).mp hx).2
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · rw [adjP2 x hx' z hz]
            constructor
            · rintro (h | ⟨h, -⟩)
              · exact h
              · exact absurd h hxb'
            · intro h; exact Or.inl h
          · rw [adjP1 x hx' _ (bmem 1)]
            constructor
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · exact absurd h.symm (abne 1)
              · exact absurd h hxb'
            · rintro ⟨-, h⟩
              exact (disj12 _ (bmem 1) (by rw [h]; exact amem 2)).elim)
        (by
          intro x hx z hz
          simp only [List.mem_singleton] at hx
          subst hx
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · rw [adj12 _ (amem 1) z hz]
            constructor
            · rintro (h | ⟨h, -⟩)
              · exact h
              · exact absurd h (abne 1)
            · intro h; exact Or.inl h
          · constructor
            · intro h; exact absurd h (abnadj 1)
            · rintro ⟨-, h⟩
              exact (disj12 _ (bmem 1) (by rw [h]; exact amem 2)).elim)
        ⟨x, hxd, hyx⟩ ⟨a 1, by simp, y1⟩ ⟨b 1, by simp, yb⟩
      rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact ya' h
      · exact ya' h
      · exact y2 h
    · have := l24 G hG y P'.dropLast [a 1] (R 2) a' (a 1) (a 2) Q0ip (ip_single G _)
        (hR.1 2).1 Q0h rfl (ha 2)
        (by
          intro x hx
          simp only [List.mem_singleton]
          rintro rfl
          exact disjP1 _ (List.dropLast_subset _ hx) (amem 1))
        (fun x hx => disjP2 _ (List.dropLast_subset _ hx))
        (by
          intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact disj12 _ (amem 1))
        (by
          intro x hx z hz
          simp only [List.mem_singleton] at hz
          subst hz
          have hxb' := ((dl1 x).mp hx).2
          rw [adjP1 x (List.dropLast_subset _ hx) _ (amem 1)]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hxb'
          · intro h; exact Or.inl h)
        (by
          intro x hx z hz
          have hx' := List.dropLast_subset _ hx
          have hxb' := ((dl1 x).mp hx).2
          rw [adjP2 x hx' z hz]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hxb'
          · intro h; exact Or.inl h)
        (by
          intro x hx z hz
          simp only [List.mem_singleton] at hx
          subst hx
          rw [adj12 _ (amem 1) z hz]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h (abne 1)
          · intro h; exact Or.inl h)
        ⟨x, hxd, hyx⟩ ⟨a 1, by simp, y1⟩ ⟨b 2, bmem 2, yb⟩
      rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact ya' h
      · exact ya' h
      · exact y2 h
  -- Step B: y is not adjacent to b 0
  have stepB : ¬ G.Adj y (b 0) := by
    intro yb0
    have hL : IsInducedPath G (a 1 :: P') := by
      refine ip_cons hP'ip (fun h => disjP1 _ h (amem 1)) ?_
      intro x hx
      rw [G.adj_comm, adjP1 x hx _ (amem 1), ha']
      constructor
      · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
        · rfl
        · exact absurd h (abne 1)
      · intro h; exact Or.inl ⟨(Option.some_inj.mp h).symm, rfl⟩
    have := list_apex hG hL (by simp; omega) (by rfl) (getLast?_cons_of hb')
      (v := y) (by
        simp only [List.mem_cons, not_or]
        exact ⟨G.ne_of_adj y1, yP'⟩) (by
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp [y1]
        · constructor
          · intro h
            by_cases hwa : w = a'
            · subst hwa; exact absurd h ya'
            by_cases hwb : w = b 0
            · exact Or.inr hwb
            · exact absurd h (stepA w hw hwa hwb)
          · rintro (rfl | rfl)
            · exact y1
            · exact yb0)
    simp only [List.length_cons, Nat.add_sub_cancel] at this
    obtain ⟨k1, hk1⟩ := this
    obtain ⟨k2, hk2⟩ := hP'even
    omega
  -- Step C: y is adjacent to b 1 and b 2
  have yb1 : G.Adj y (b 1) ∧ G.Adj y (b 2) := by
    obtain ⟨p, q, hpq, hp, hq⟩ := hyb
    fin_cases p <;> fin_cases q <;> simp at hpq hp hq ⊢ <;> tauto
  -- Step D: y has a neighbour in the interior of R 2
  have stepD : ∃ x ∈ R 2, x ≠ b 2 ∧ G.Adj y x := by
    by_contra hcon
    push Not at hcon
    have hL : IsInducedPath G (a 0 :: R 2) := by
      refine ip_cons (hR.1 2).1 (fun h => pr_disj hR (i := 0) (j := 2) (by decide) (amem 0) h) ?_
      intro x hx
      rw [pr_adj hR ha hb (i := 0) (j := 2) (by decide) (amem 0) hx, ha 2]
      constructor
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · rfl
        · exact absurd h (abne 0)
      · intro h; exact Or.inl ⟨rfl, (Option.some_inj.mp h).symm⟩
    have yR2 : y ∉ R 2 := by
      intro hy
      rcases (pr_adj hR ha hb (i := 2) (j := 0) (by decide) hy (amem 0)).mp y0 with
        ⟨rfl, -⟩ | ⟨-, h⟩
      · exact abnadj 2 yb1.2
      · exact abne 0 h
    have := list_apex hG hL (by have := (heven 2).2; simp; omega) (by rfl)
      (getLast?_cons_of (hb 2)) (v := y) (by
        simp only [List.mem_cons, not_or]
        exact ⟨G.ne_of_adj y0, yR2⟩) (by
        intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp [y0]
        · constructor
          · intro h
            by_cases hwb : w = b 2
            · exact Or.inr hwb
            · exact absurd h (hcon w hw hwb)
          · rintro (rfl | rfl)
            · exact y0
            · exact yb1.2)
    simp only [List.length_cons, Nat.add_sub_cancel] at this
    obtain ⟨k1, hk1⟩ := this
    obtain ⟨k2, hk2⟩ := (heven 2).1
    have := (heven 2).2
    omega
  -- Step E: link y onto the triangle {a', a 1, a 2}
  obtain ⟨x, hxR, hxb, hyx⟩ := stepD
  have dl2 := fun w => mem_dropLast_iff (x := w) (hR.1 2).1.2.1 (hb 2)
  have Q0ip : IsInducedPath G (P' ++ [b 1]) := by
    refine ip_append_single hP'ip (fun h => disjP1 _ h (bmem 1)) ?_
    intro w hw
    rw [adjP1 w hw _ (bmem 1), hb']
    constructor
    · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
      · exact absurd h.symm (abne 1)
      · rfl
    · intro h; exact Or.inr ⟨(Option.some_inj.mp h).symm, rfl⟩
  have := l24 G hG y (P' ++ [b 1]) [a 1] (R 2).dropLast a' (a 1) (a 2) Q0ip (ip_single G _)
    (ip_dropLast (hR.1 2).1 (hR.1 2).2) (by simp [List.head?_append, ha'])
    rfl (by rw [List.head?_dropLast, if_pos (by have := (heven 2).2; omega)]; exact ha 2)
    (by
      intro w hw
      simp only [List.mem_singleton]
      rintro rfl
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | hw
      · exact disjP1 _ hw (amem 1)
      · exact abne 1 hw)
    (by
      intro w hw h
      have h' := List.dropLast_subset _ h
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact disjP2 _ hw h'
      · exact disj12 _ (bmem 1) h')
    (by
      intro w hw h
      simp only [List.mem_singleton] at hw
      subst hw
      exact disj12 _ (amem 1) (List.dropLast_subset _ h))
    (by
      intro w hw z hz
      simp only [List.mem_singleton] at hz
      subst hz
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · rw [adjP1 w hw _ (amem 1)]
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact h
          · exact absurd h (abne 1)
        · intro h; exact Or.inl h
      · constructor
        · intro h; exact absurd (G.adj_comm _ _ |>.mp h) (abnadj 1)
        · rintro ⟨h, -⟩
          exact (disjP1 _ (h ▸ ha'mem) (bmem 1)).elim)
    (by
      intro w hw z hz
      have hz' := List.dropLast_subset _ hz
      have hzb := ((dl2 z).mp hz).2
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · rw [adjP2 w hw z hz']
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact h
          · exact absurd h hzb
        · intro h; exact Or.inl h
      · rw [adj12 _ (bmem 1) z hz']
        constructor
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h.symm (abne 1)
          · exact absurd h hzb
        · rintro ⟨h, -⟩
          exact (disjP1 _ (h ▸ ha'mem) (bmem 1)).elim)
    (by
      intro w hw z hz
      simp only [List.mem_singleton] at hw
      subst hw
      have hz' := List.dropLast_subset _ hz
      rw [adj12 _ (amem 1) z hz']
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h (abne 1)
      · intro h; exact Or.inl h)
    ⟨b 1, by simp, yb1.1⟩ ⟨a 1, by simp, y1⟩ ⟨x, (dl2 x).mpr ⟨hxR, hxb⟩, hyx⟩
  rcases this with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact ya' h
  · exact ya' h
  · exact y2 h

theorem prism_comp {G : SimpleGraph V} {R : Fin 3 → List V} (hR : IsPrism G R) {f : Fin 3 → Fin 3}
    (hf : Function.Injective f) : IsPrism G (R ∘ f) :=
  ⟨fun i => hR.1 (f i), fun i j hij => hR.2.1 (f i) (f j) (hf.ne hij),
    fun i j hij => hR.2.2 (f i) (f j) (hf.ne hij)⟩

theorem main74 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (heven : ∀ i, Even ((R i).length - 1) ∧ 3 ≤ (R i).length) (i : Fin 3) (P' : List V)
    (a' : V) (hP'a : P'.head? = some a') (hP'b : P'.getLast? = some (b i))
    (hR' : IsPrism G (Function.update R i P')) (y : V) (hy : IsMajor G a b y) :
    ∃ j k, j ≠ k ∧ G.Adj y (Function.update a i a' j) ∧ G.Adj y (Function.update a i a' k) := by
  by_contra H
  push Not at H
  obtain ⟨⟨p, q, hpq, hp, hq⟩, hyb⟩ := hy
  simp only [Set.mem_setOf_eq] at hp hq
  have hu_i : Function.update a i a' i = a' := by simp
  have hu_o : ∀ t, t ≠ i → Function.update a i a' t = a t := fun t ht =>
    Function.update_of_ne ht _ _
  have ya' : ¬ G.Adj y a' := by
    intro h
    by_cases hpi : p = i
    · subst hpi
      exact H p q hpq (by rw [hu_i]; exact h) (by rw [hu_o q (Ne.symm hpq)]; exact hq)
    · exact H i p (Ne.symm hpi) (by rw [hu_i]; exact h) (by rw [hu_o p hpi]; exact hp)
  have hpair : ∀ m n, m ≠ i → n ≠ i → m ≠ n → G.Adj y (a m) → ¬ G.Adj y (a n) := by
    intro m n hm hn hmn h1 h2
    exact H m n hmn (by rw [hu_o m hm]; exact h1) (by rw [hu_o n hn]; exact h2)
  obtain ⟨m, hmi, yi, ym⟩ : ∃ m, m ≠ i ∧ G.Adj y (a i) ∧ G.Adj y (a m) := by
    by_cases hpi : p = i
    · subst hpi; exact ⟨q, Ne.symm hpq, hp, hq⟩
    · by_cases hqi : q = i
      · subst hqi; exact ⟨p, hpi, hq, hp⟩
      · exact absurd hq (hpair p q hpi hqi hpq hp)
  obtain ⟨n, hni, hnm⟩ : ∃ n : Fin 3, n ≠ i ∧ n ≠ m := by
    fin_cases i <;> fin_cases m <;> simp at hmi ⊢ <;> decide
  have yn : ¬ G.Adj y (a n) := hpair m n hmi hni (Ne.symm hnm) ym
  set f : Fin 3 → Fin 3 := ![i, m, n] with hf
  have finj : Function.Injective f := by
    intro x z hxz
    fin_cases x <;> fin_cases z <;> simp [f] at hxz ⊢ <;> simp_all [eq_comm]
  have fsurj : Function.Surjective f := Finite.injective_iff_surjective.mp finj
  refine core74 G hG (R ∘ f) (a ∘ f) (b ∘ f) (prism_comp hR finj) (fun t => ha (f t))
    (fun t => hb (f t)) (fun t => heven (f t)) (Function.update R i P' ∘ f) a'
    (prism_comp hR' finj) ?_ ?_ ?_ ?_ y ?_ yi ym yn ya'
  · simp [f, Function.update_of_ne hmi]
  · simp [f, Function.update_of_ne hni]
  · simpa [f] using hP'a
  · simpa [f] using hP'b
  · obtain ⟨p1, q1, hpq1, hp1, hq1⟩ := hyb
    obtain ⟨p2, rfl⟩ := fsurj p1
    obtain ⟨q2, rfl⟩ := fsurj q1
    exact ⟨p2, q2, fun h => hpq1 (h ▸ rfl), hp1, hq1⟩

end SPGT.S10H

open StrongPerfectGraph.Main SPGT SPGT.S10

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (heven : ∀ i, Even ((R i).length - 1) ∧ 3 ≤ (R i).length) (i : Fin 3) (P' : List V)
    (a' : V) (hP'a : P'.head? = some a') (hP'b : P'.getLast? = some (b i))
    (hR' : IsPrism G (Function.update R i P')) (y : V) (hy : IsMajor G a b y) :
    ∃ j k, j ≠ k ∧ G.Adj y (Function.update a i a' j) ∧ G.Adj y (Function.update a i a' k) :=
  SPGT.S10H.main74 G hG R a b hR ha hb heven i P' a' hP'a hP'b hR' y hy
