-- Prove2me | solution 1 for SPGT.S10.lemma_10_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:32.841661+00:00
-- url     : https://prove2.me/submissions/d28e06f7-9fe6-436d-a675-ed7944a41ef2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Theorems.hex_94.hex_39.Thm_SPGT_S10_lemma_10_1
import Theorems.hex_f1.hex_e0.Thm_SPGT_S10_lemma_10_2

open StrongPerfectGraph.Main SPGT SPGT.S10

namespace SPGT.S10A3
variable {V : Type*}

theorem fin3 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ z → w = x ∨ w = y := by decide

theorem fin3ex : ∀ l : Fin 3, ∃ p q : Fin 3, p ≠ q ∧ p ≠ l ∧ q ≠ l := by decide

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

theorem head_ne_last {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length)
    {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (h.2.1.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega

theorem pr_adj {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i)) {i j : Fin 3}
    (hij : i ≠ j) {x y : V} (hx : x ∈ R i) (hy : y ∈ R j) :
    G.Adj x y ↔ (x = a i ∧ y = a j) ∨ (x = b i ∧ y = b j) := by
  rw [hR.2.2 i j hij x hx y hy, ha i, ha j, hb i, hb j]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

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

theorem third : ∀ i l : Fin 3, i ≠ l → ∃ j, j ≠ i ∧ j ≠ l := by decide

theorem ip_reverse {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) :
    IsInducedPath G l.reverse := by
  obtain ⟨hne, hnd, hA⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨l.length - 1 - i, by omega⟩ ⟨l.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega

theorem ip_tail {G : SimpleGraph V} {h : V} {t : List V} (hp : IsInducedPath G (h :: t))
    (ht : t ≠ []) : IsInducedPath G t := by
  obtain ⟨-, hnd, hA⟩ := hp
  refine ⟨ht, (List.nodup_cons.mp hnd).2, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  have := hA ⟨i + 1, by simp⟩ ⟨j + 1, by simp⟩
  simp only [List.get_eq_getElem, List.getElem_cons_succ] at this
  simp only [List.get_eq_getElem]
  rw [this]
  omega

theorem tail_facts {G : SimpleGraph V} {p : List V} {h z : V} (hp : IsInducedPath G p)
    (h2 : 2 ≤ p.length) (hh : p.head? = some h) (hz : p.getLast? = some z) :
    ∃ t, p = h :: t ∧ IsInducedPath G t ∧ t.head?.isSome ∧ t.getLast? = some z ∧
      (∀ x, x ∈ t ↔ x ∈ p ∧ x ≠ h) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
  have ht : t ≠ [] := by rintro rfl; simp at h2
  refine ⟨t, rfl, ip_tail hp ht, ?_, ?_, ?_⟩
  · cases t with
    | nil => exact absurd rfl ht
    | cons y s => simp
  · cases t with
    | nil => exact absurd rfl ht
    | cons y s =>
      rw [List.getLast?_cons_cons] at hz
      exact hz
  · intro x
    have hnd := hp.2.1
    constructor
    · intro hx
      refine ⟨List.mem_cons_of_mem _ hx, ?_⟩
      rintro rfl
      exact (List.nodup_cons.mp hnd).1 hx
    · rintro ⟨hx, hxh⟩
      rcases List.mem_cons.mp hx with h' | h'
      · exact absurd h' hxh
      · exact h'

theorem prism_rev {G : SimpleGraph V} {R : Fin 3 → List V} (hR : IsPrism G R) :
    IsPrism G (revP R) := by
  refine ⟨fun i => ⟨ip_reverse (hR.1 i).1, by simpa [revP] using (hR.1 i).2⟩, ?_, ?_⟩
  · intro i j hij x hx
    simp only [revP, List.mem_reverse] at hx ⊢
    exact hR.2.1 i j hij x hx
  · intro i j hij x hx y hy
    simp only [revP, List.mem_reverse, List.head?_reverse, List.getLast?_reverse] at hx hy ⊢
    rw [hR.2.2 i j hij x hx y hy]
    tauto

theorem pverts_rev (R : Fin 3 → List V) : pverts (revP R) = pverts R := by
  ext x
  simp [pverts, revP]

theorem reach_chain {G : SimpleGraph V} {T : Finset V} {p : List V}
    (hT : ∀ x ∈ p, x ∈ T) (hc : ∀ k (h : k + 1 < p.length), G.Adj p[k] p[k + 1]) :
    ∀ x ∈ p, ∀ y ∈ p, (SPGT.RR.Hgraph G T).Reachable x y := by
  have key : ∀ k (hk : k < p.length), (SPGT.RR.Hgraph G T).Reachable p[0] p[k] := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ n ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨hc n hk, hT _ (List.getElem_mem _), hT _ (List.getElem_mem _)⟩
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  exact (key i hi).symm.trans (key j hj)

theorem ip_chain {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    ∀ k (h : k + 1 < p.length), G.Adj p[k] p[k + 1] := by
  intro k h
  have := (hp.2.2 ⟨k, by omega⟩ ⟨k + 1, h⟩).mpr (Or.inl rfl)
  simpa using this

theorem hreach_of_conn {G : SimpleGraph V} {F : Set V} {T : Finset V} (hFT : ∀ x ∈ F, x ∈ T)
    (hF : IsConnectedSet G F) {u w : V} (hu : u ∈ F) (hw : w ∈ F) :
    (SPGT.RR.Hgraph G T).Reachable u w := by
  let f : G.induce F →g SPGT.RR.Hgraph G T :=
    ⟨fun x => x.1, fun {x y} hxy =>
      (⟨hxy, hFT _ x.2, hFT _ y.2⟩ : G.Adj x.1 y.1 ∧ x.1 ∈ T ∧ y.1 ∈ T)⟩
  exact (hF u hu w hw).map f

theorem ipath_of_reach {G : SimpleGraph V} {T : Finset V} {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hr : (SPGT.RR.Hgraph G T).Reachable u w) :
    ∃ p : List V, IsInducedPath G p ∧ p.head? = some u ∧ p.getLast? = some w ∧
      ∀ x ∈ p, x ∈ T := by
  obtain ⟨ℓ, q, hq, h0, hℓ, hT⟩ := SPGT.RR.exists_induced_path G T hu hw hr
  refine ⟨(List.range (ℓ + 1)).map q, SPGT.RR.isInducedPath_of_IP hq, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?]
    simp [h0]
  · rw [List.getLast?_eq_getElem?]
    simp [hℓ]
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact hT t (by omega)

theorem minpath [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F N T : Set V}
    (hF : IsConnectedSet G F) {u w : V} (huF : u ∈ F) (huN : u ∈ N) (hwF : w ∈ F)
    (hwT : w ∈ T) :
    ∃ ℓ q, SPGT.RR.IP G q ℓ ∧ q 0 ∈ N ∧ q ℓ ∈ T ∧ (∀ t ≤ ℓ, q t ∈ F) ∧
      ∀ t, 1 ≤ t → t ≤ ℓ → q t ∉ N := by
  classical
  have hex : ∃ ℓ, ∃ q : ℕ → V, SPGT.RR.IP G q ℓ ∧ q 0 ∈ N ∧ q ℓ ∈ T ∧ ∀ t ≤ ℓ, q t ∈ F := by
    have hr := hreach_of_conn (T := F.toFinset) (by simp) hF huF hwF
    obtain ⟨ℓ, q, hq, h0, hℓ, hT⟩ :=
      SPGT.RR.exists_induced_path G F.toFinset (by simpa using huF) (by simpa using hwF) hr
    exact ⟨ℓ, q, hq, h0 ▸ huN, hℓ ▸ hwT, fun t ht => by simpa using hT t ht⟩
  obtain ⟨q, hq, h0, hℓ, hF'⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, q, hq, h0, hℓ, hF', ?_⟩
  intro t h1 h2 htN
  apply Nat.find_min hex (show Nat.find hex - t < Nat.find hex by omega)
  refine ⟨fun s => q (t + s), hq.sub t _ (by omega) le_rfl, by simpa using htN, ?_,
    fun s hs => hF' _ (by omega)⟩
  show q (t + (Nat.find hex - t)) ∈ T
  rw [show t + (Nat.find hex - t) = Nat.find hex by omega]
  exact hℓ

theorem conn_IP {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : SPGT.RR.IP G q ℓ) :
    IsConnectedSet G {v | ∃ t ≤ ℓ, q t = v} := by
  have key : ∀ t (ht : t ≤ ℓ), (G.induce {v | ∃ t ≤ ℓ, q t = v}).Reachable
      ⟨q 0, 0, Nat.zero_le _, rfl⟩ ⟨q t, t, ht, rfl⟩ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ n ih =>
      intro ht
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact (hq.adj n (n + 1) (by omega) ht).mpr (Or.inl rfl)
  rintro u ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩
  exact (key s hs).symm.trans (key t ht)

theorem reach_IP {G : SimpleGraph V} {T : Finset V} {q : ℕ → V} {ℓ : ℕ}
    (hq : SPGT.RR.IP G q ℓ) (hT : ∀ t, 1 ≤ t → t ≤ ℓ → q t ∈ T) :
    ∀ t, 1 ≤ t → t ≤ ℓ → (SPGT.RR.Hgraph G T).Reachable (q 1) (q t) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ n ih =>
    intro _ ht
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; rfl
    · refine (ih hn (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨(hq.adj n (n + 1) (by omega) ht).mpr (Or.inl rfl), hT n hn (by omega),
        hT (n + 1) (by omega) ht⟩

theorem len3 {p : List V} {x z y : V} (hh : p.head? = some x) (hl : p.getLast? = some z)
    (hy : y ∈ p) (hyx : y ≠ x) (hyz : y ≠ z) : 3 ≤ p.length := by
  rcases p with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, t⟩⟩⟩ <;> simp_all

theorem b_ne_a {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i)) (i m : Fin 3) :
    b i ≠ a m := by
  by_cases h : m = i
  · subst h; exact (head_ne_last (hR.1 m).1 (hR.1 m).2 (ha m) (hb m)).symm
  · intro he
    exact hR.2.1 i m (Ne.symm h) _ (mem_of_last (hb i)) (he ▸ mem_of_head (ha m))

/-- The linking contradiction of 10.3 (the case `i ≠ l` of 10.1.4 with `n = 1`). -/
theorem link_core [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (i l : Fin 3) (hil : i ≠ l) (x1 : V) (hx1i : x1 ∈ R i) (hx1a : x1 ≠ a i)
    (ℓ : ℕ) (q : ℕ → V) (hq : SPGT.RR.IP G q ℓ) (hqK : ∀ t ≤ ℓ, q t ∉ pverts R)
    (hqℓ : G.Adj (q ℓ) x1)
    (hmin : ∀ t, 1 ≤ t → t ≤ ℓ → ∀ m, m ≠ i → ∀ y ∈ R m, ¬ G.Adj (q t) y)
    (i' j' : Fin 3) (hij : i' ≠ j') (hil' : i' ≠ l) (hjl' : j' ≠ l)
    (hv1 : G.Adj (q 0) (a i')) (hv2 : G.Adj (q 0) (a j'))
    (k : V) (hk : k ∈ R l) (hka : k ≠ a l) (hvk : G.Adj (q 0) k)
    (hrest : ∀ k' ∈ pverts R, k' ≠ a l → G.Adj (q 0) k' →
      (k' = a i' ∨ k' = a j') ∨ k' ∈ R l) : False := by
  classical
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  obtain ⟨j, hji, hjl⟩ := third i l hil
  have hvj : G.Adj (q 0) (a j) := by
    rcases fin3 i' j' l j hij hil' hjl' hjl with h | h
    · rw [h]; exact hv1
    · rw [h]; exact hv2
  have hnb : ∀ m, m ≠ l → ¬ G.Adj (q 0) (b m) := by
    intro m hml hadj
    have hne : b m ≠ a l := b_ne_a hR ha hb m l
    rcases hrest (b m) (hpv m _ (hbR m)) hne hadj with (h | h) | h
    · exact b_ne_a hR ha hb m i' h
    · exact b_ne_a hR ha hb m j' h
    · exact hR.2.1 m l hml _ (hbR m) h
  -- the connected set S
  let S : Finset V := (Finset.image q (Finset.Icc 1 ℓ)) ∪ ((R i).toFinset.erase (a i))
  have hSmem : ∀ x, x ∈ S ↔ (∃ t, 1 ≤ t ∧ t ≤ ℓ ∧ q t = x) ∨ (x ∈ R i ∧ x ≠ a i) := by
    intro x
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_erase,
      List.mem_toFinset]
    constructor
    · rintro (⟨t, ⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨t, h1, h2, h3⟩
      · exact Or.inr ⟨h2, h1⟩
    · rintro (⟨t, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨t, ⟨h1, h2⟩, h3⟩
      · exact Or.inr ⟨h2, h1⟩
  -- R i minus a i
  obtain ⟨ti, hRi, hti, -, htil, htimem⟩ := tail_facts (hR.1 i).1 (hR.1 i).2 (ha i) (hb i)
  have hx1t : x1 ∈ ti := (htimem x1).mpr ⟨hx1i, hx1a⟩
  have hbit : b i ∈ ti := mem_of_last htil
  have hrti : ∀ x ∈ ti, ∀ y ∈ ti, (SPGT.RR.Hgraph G S).Reachable x y :=
    reach_chain (fun x hx => (hSmem x).mpr (Or.inr ((htimem x).mp hx))) (ip_chain hti)
  -- a neighbour s of q 0 in S reachable from b i
  obtain ⟨s, hsS, hvs, hrs⟩ : ∃ s ∈ S, G.Adj (q 0) s ∧ (SPGT.RR.Hgraph G S).Reachable (b i) s := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0
      exact ⟨x1, (hSmem x1).mpr (Or.inr ⟨hx1i, hx1a⟩), hqℓ, hrti _ hbit _ hx1t⟩
    · have hq1 : q 1 ∈ S := (hSmem _).mpr (Or.inl ⟨1, le_rfl, hpos, rfl⟩)
      have hqℓS : q ℓ ∈ S := (hSmem _).mpr (Or.inl ⟨ℓ, hpos, le_rfl, rfl⟩)
      have hx1S : x1 ∈ S := (hSmem x1).mpr (Or.inr ⟨hx1i, hx1a⟩)
      refine ⟨q 1, hq1, (hq.adj 0 1 (by omega) hpos).mpr (Or.inl rfl), ?_⟩
      refine (hrti _ hbit _ hx1t).trans ?_
      refine (SimpleGraph.Adj.reachable (G := SPGT.RR.Hgraph G S) (u := x1) (v := q ℓ)
        ⟨hqℓ.symm, hx1S, hqℓS⟩).trans ?_
      exact (reach_IP hq (fun t h1 h2 => (hSmem _).mpr (Or.inl ⟨t, h1, h2, rfl⟩)) ℓ hpos
        le_rfl).symm
  have hbiS : b i ∈ S := (hSmem _).mpr (Or.inr ((htimem _).mp hbit))
  obtain ⟨Q0, hQ0, hQ0h, hQ0l, hQ0S⟩ := ipath_of_reach hbiS hsS hrs
  -- R l minus a l, reversed
  obtain ⟨tl, hRl, htl, -, htll, htlmem⟩ := tail_facts (hR.1 l).1 (hR.1 l).2 (ha l) (hb l)
  -- facts about S
  have hSc : ∀ x ∈ Q0, ((x ∈ R i ∧ x ≠ a i) ∨
      (x ∉ pverts R ∧ ∀ m, m ≠ i → ∀ y ∈ R m, ¬ G.Adj x y)) := by
    intro x hx
    rcases (hSmem x).mp (hQ0S x hx) with ⟨t, h1, h2, rfl⟩ | h
    · exact Or.inr ⟨hqK t h2, hmin t h1 h2⟩
    · exact Or.inl h
  have hcross : ∀ m, m ≠ i → ∀ x ∈ Q0, ∀ y ∈ R m,
      (G.Adj x y ↔ x = b i ∧ y = b m) := by
    intro m hmi x hx y hy
    rcases hSc x hx with ⟨hxi, hxa⟩ | ⟨hxK, hxn⟩
    · rw [pr_adj hR ha hb (Ne.symm hmi) hxi hy]
      constructor
      · rintro (⟨h, -⟩ | h)
        · exact absurd h hxa
        · exact h
      · exact Or.inr
    · constructor
      · intro h; exact absurd h (hxn m hmi y hy)
      · rintro ⟨rfl, -⟩; exact absurd (hpv i _ (hbR i)) hxK
  have hdisj : ∀ m, m ≠ i → ∀ x ∈ Q0, x ∉ R m := by
    intro m hmi x hx hxm
    rcases hSc x hx with ⟨hxi, -⟩ | ⟨hxK, -⟩
    · exact hR.2.1 i m (Ne.symm hmi) x hxi hxm
    · exact hxK (hpv m x hxm)
  have hres := l24 G hG (q 0) Q0 tl.reverse (R j).reverse (b i) (b l) (b j) hQ0
    (ip_reverse htl) (ip_reverse (hR.1 j).1) hQ0h (by rw [List.head?_reverse, htll])
    (by rw [List.head?_reverse, hb j])
    (fun x hx hx' => hdisj l (Ne.symm hil) x hx ((htlmem x).mp (List.mem_reverse.mp hx')).1)
    (fun x hx hx' => hdisj j hji x hx (List.mem_reverse.mp hx'))
    (fun x hx hx' => hR.2.1 l j (Ne.symm hjl) x ((htlmem x).mp (List.mem_reverse.mp hx)).1
      (List.mem_reverse.mp hx'))
    (fun x hx y hy => hcross l (Ne.symm hil) x hx y ((htlmem y).mp (List.mem_reverse.mp hy)).1)
    (fun x hx y hy => hcross j hji x hx y (List.mem_reverse.mp hy))
    (fun x hx y hy => by
      have hx' := (htlmem x).mp (List.mem_reverse.mp hx)
      rw [pr_adj hR ha hb (Ne.symm hjl) hx'.1 (List.mem_reverse.mp hy)]
      constructor
      · rintro (⟨h, -⟩ | h)
        · exact absurd h hx'.2
        · exact h
      · exact Or.inr)
    ⟨s, mem_of_last hQ0l, hvs⟩ ⟨k, List.mem_reverse.mpr ((htlmem k).mpr ⟨hk, hka⟩), hvk⟩
    ⟨a j, List.mem_reverse.mpr (haR j), hvj⟩
  rcases hres with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact hnb i hil h
  · exact hnb i hil h
  · exact hnb j hjl h

theorem main [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G)
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hmaj : ∀ v ∈ F, ¬ IsMajor G a b v) (i : Fin 3) (x1 : V)
    (hx1 : x1 ∈ attach G (pverts R) F) (hx1i : x1 ∈ R i) (hx1a : x1 ≠ a i) (hx1b : x1 ≠ b i)
    (x2 : V) (hx2 : x2 ∈ attach G (pverts R) F) (hx2i : x2 ∉ R i) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out4At G R a i f ∨ Out4At G (revP R) b i f) := by
  classical
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  let N : Set V := {v | ∃ m, m ≠ i ∧ ∃ y ∈ R m, G.Adj v y}
  obtain ⟨⟨m2, hm2⟩, u, huF, hux⟩ := hx2
  have hm2i : m2 ≠ i := by rintro rfl; exact hx2i hm2
  obtain ⟨-, w, hwF, hwx⟩ := hx1
  obtain ⟨ℓ, q, hq, hq0, hqℓ, hqF, hmin⟩ := minpath (N := N) (T := {v | G.Adj v x1}) hF huF
    ⟨m2, hm2i, x2, hm2, hux⟩ hwF hwx
  have hqℓ : G.Adj (q ℓ) x1 := hqℓ
  have hqK : ∀ t ≤ ℓ, q t ∉ pverts R := fun t ht => hFK _ (hqF t ht)
  have hmin' : ∀ t, 1 ≤ t → t ≤ ℓ → ∀ m, m ≠ i → ∀ y ∈ R m, ¬ G.Adj (q t) y :=
    fun t h1 h2 m hm y hy hadj => hmin t h1 h2 ⟨m, hm, y, hy, hadj⟩
  let F' : Set V := {v | ∃ t ≤ ℓ, q t = v}
  have hF'F : ∀ v ∈ F', v ∈ F := by rintro v ⟨t, ht, rfl⟩; exact hqF t ht
  have hN : ∀ v ∈ F', ∀ m, m ≠ i → ∀ y ∈ R m, G.Adj v y → v = q 0 := by
    rintro v ⟨t, ht, rfl⟩ m hm y hy hadj
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]
    · exact absurd hadj (hmin' t h ht m hm y hy)
  have hloc' : ¬ IsLocal R a b (attach G (pverts R) F') := by
    obtain ⟨m0, hm0i, y0, hy0, hqy0⟩ := hq0
    have hA1 : x1 ∈ attach G (pverts R) F' := ⟨hpv i _ hx1i, q ℓ, ⟨ℓ, le_rfl, rfl⟩, hqℓ⟩
    have hA2 : y0 ∈ attach G (pverts R) F' := ⟨hpv m0 _ hy0, q 0, ⟨0, Nat.zero_le _, rfl⟩, hqy0⟩
    have hidx : ∀ m, x1 ∈ R m → m = i := by
      intro m hm
      by_contra h
      exact hR.2.1 i m (Ne.symm h) x1 hx1i hm
    rintro (⟨m, hm⟩ | hm | hm)
    · have := hidx m (hm hA1)
      subst this
      exact hR.2.1 m0 m hm0i y0 hy0 (hm hA2)
    · obtain ⟨m, hm'⟩ := hm hA1
      have := hidx m (hm' ▸ haR m)
      subst this
      exact hx1a hm'.symm
    · obtain ⟨m, hm'⟩ := hm hA1
      have := hidx m (hm' ▸ hbR m)
      subst this
      exact hx1b hm'.symm
  obtain ⟨f, hf, hfF, hout⟩ := lemma_10_1 G hG R a b hR ha hb F' (fun v hv => hFK v (hF'F v hv))
    (conn_IP hq) hloc' (fun v hv => hmaj v (hF'F v hv))
  obtain ⟨v, hv⟩ : ∃ v, f.head? = some v := by
    cases f with
    | nil => exact absurd rfl hf.1
    | cons w t => exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, f.getLast? = some w := by
    cases hf' : f.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at hf'; exact absurd hf' hf.1
    | some w => exact ⟨w, rfl⟩
  have hvf := mem_of_head hv
  have hwf := mem_of_last hw
  have hvF' := hfF v hvf
  have hwF' := hfF w hwf
  have hvF := hF'F v hvF'
  have hlen3 : 3 ≤ (R i).length := len3 (ha i) (hb i) hx1i hx1a hx1b
  obtain ⟨o, hoi⟩ : ∃ o, o ≠ i := by
    obtain ⟨p, q, hpq, -, -⟩ := fin3ex i
    by_cases h : p = i
    · exact ⟨q, fun h' => hpq (h.trans h'.symm)⟩
    · exact ⟨p, h⟩
  rcases hout with ⟨i', j', t, s, hO⟩ | ⟨hlen, hO⟩ | ⟨hlen, i', j', hij, hO⟩ | ⟨l', hO | hO⟩
  · -- outcome 10.1.1: excluded by 10.2 and minimality
    exfalso
    have h12 := lemma_10_2 G hG R a b hR ha hb f hf (fun v hv => hFK v (hF'F v (hfF v hv)))
      (fun v hv => hmaj v (hF'F v (hfF v hv))) i' j' t s hO
    rcases h12 with ⟨hl1, hl2⟩ | h12
    · obtain ⟨hij, ht, hs, hO⟩ := hO
      have hi'i : i' ≠ i := by rintro rfl; omega
      have hj'i : j' ≠ i := by rintro rfl; omega
      have ht0 : t = 0 := by omega
      have hs0 : s = 0 := by omega
      subst ht0 hs0
      have e0 : ∀ m, (R m)[0]? = some (a m) := fun m => by rw [← List.head?_eq_getElem?]; exact ha m
      have e1 : ∀ m, (R m).length = 2 → (R m)[0 + 1]? = some (b m) := fun m hm => by
        have := hb m
        rw [List.getLast?_eq_getElem?, hm] at this
        exact this
      have va : G.Adj v (a i') :=
        (hO v hvf _ (hpv i' _ (haR i'))).mpr (Or.inl ⟨hv, Or.inl (e0 i')⟩)
      have vb : G.Adj v (b i') :=
        (hO v hvf _ (hpv i' _ (hbR i'))).mpr (Or.inl ⟨hv, Or.inr (e1 i' hl1)⟩)
      have wa : G.Adj w (a j') :=
        (hO w hwf _ (hpv j' _ (haR j'))).mpr (Or.inr ⟨hw, Or.inl (e0 j')⟩)
      have wb : G.Adj w (b j') :=
        (hO w hwf _ (hpv j' _ (hbR j'))).mpr (Or.inr ⟨hw, Or.inr (e1 j' hl2)⟩)
      have hv0 := hN v hvF' i' hi'i _ (haR i') va
      have hw0 := hN w hwF' j' hj'i _ (haR j') wa
      have hvw : v = w := hv0.trans hw0.symm
      subst hvw
      exact hmaj v hvF ⟨⟨i', j', hij, va, wa⟩, ⟨i', j', hij, vb, wb⟩⟩
    · exact hnd h12
  · -- outcome 10.1.2
    exfalso
    have va : G.Adj v (a o) := (hO v hvf _ (hpv o _ (haR o))).mpr (Or.inl ⟨hv, o, rfl⟩)
    have wb : G.Adj w (b o) := (hO w hwf _ (hpv o _ (hbR o))).mpr (Or.inr ⟨hw, o, rfl⟩)
    have hv0 := hN v hvF' o hoi _ (haR o) va
    have hw0 := hN w hwF' o hoi _ (hbR o) wb
    exact head_ne_last hf hlen hv hw (hv0.trans hw0.symm)
  · -- outcome 10.1.3
    exfalso
    obtain ⟨p, hpi, hp⟩ : ∃ p, p ≠ i ∧ (p = i' ∨ p = j') := by
      by_cases h : i' = i
      · exact ⟨j', fun h' => hij (h.trans h'.symm), Or.inr rfl⟩
      · exact ⟨i', h, Or.inl rfl⟩
    have va : G.Adj v (a p) := (hO v hvf _ (hpv p _ (haR p))).mpr (Or.inl ⟨hv, by tauto⟩)
    have wb : G.Adj w (b p) := (hO w hwf _ (hpv p _ (hbR p))).mpr (Or.inr ⟨hw, by tauto⟩)
    have hv0 := hN v hvF' p hpi _ (haR p) va
    have hw0 := hN w hwF' p hpi _ (hbR p) wb
    exact head_ne_last hf hlen hv hw (hv0.trans hw0.symm)
  · -- outcome 10.1.4 with triangle A
    by_cases hl' : l' = i
    · subst hl'
      exact ⟨f, hf, fun v hv => hF'F v (hfF v hv), Or.inl hO⟩
    · exfalso
      have hO' := hO
      obtain ⟨i', j', hij, hil', hjl', hh, ⟨w', k, hw', hk, hka, hwk⟩, hrest⟩ := hO
      obtain ⟨e1, e2⟩ := hh v hv
      have hw'w : w' = w := Option.some_inj.mp (hw'.symm.trans hw)
      subst hw'w
      obtain ⟨p, hpi, hp⟩ : ∃ p, p ≠ i ∧ (p = i' ∨ p = j') := by
        by_cases h : i' = i
        · exact ⟨j', fun h' => hij (h.trans h'.symm), Or.inr rfl⟩
        · exact ⟨i', h, Or.inl rfl⟩
      have hv0 : v = q 0 := by
        rcases hp with rfl | rfl
        · exact hN v hvF' p hpi _ (haR p) e1
        · exact hN v hvF' p hpi _ (haR p) e2
      have hw0 : w' = q 0 := hN w' hwF' l' hl' k hk hwk
      subst hv0
      have hw0' := hw0
      subst hw0'
      refine link_core G hG R a b hR ha hb i l' (Ne.symm hl') x1 hx1i hx1a ℓ q hq hqK hqℓ hmin'
        i' j' hij hil' hjl' e1 e2 k hk hka hwk ?_
      intro k' hk' hk'a hadj
      rcases hrest (q 0) hvf k' hk' hk'a hadj with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
  · -- outcome 10.1.4 with triangle B
    by_cases hl' : l' = i
    · subst hl'
      exact ⟨f, hf, fun v hv => hF'F v (hfF v hv), Or.inr hO⟩
    · exfalso
      obtain ⟨i', j', hij, hil', hjl', hh, ⟨w', k, hw', hk, hka, hwk⟩, hrest⟩ := hO
      obtain ⟨e1, e2⟩ := hh v hv
      have hw'w : w' = w := Option.some_inj.mp (hw'.symm.trans hw)
      subst hw'w
      have hk' : k ∈ R l' := by simpa [revP] using hk
      obtain ⟨p, hpi, hp⟩ : ∃ p, p ≠ i ∧ (p = i' ∨ p = j') := by
        by_cases h : i' = i
        · exact ⟨j', fun h' => hij (h.trans h'.symm), Or.inr rfl⟩
        · exact ⟨i', h, Or.inl rfl⟩
      have hv0 : v = q 0 := by
        rcases hp with rfl | rfl
        · exact hN v hvF' p hpi _ (hbR p) e1
        · exact hN v hvF' p hpi _ (hbR p) e2
      have hw0 : w' = q 0 := hN w' hwF' l' hl' k hk' hwk
      subst hv0
      have hw0' := hw0
      subst hw0'
      have hRr := prism_rev hR
      have har : ∀ m, (revP R m).head? = some (b m) := fun m => by
        simp only [revP, List.head?_reverse]; exact hb m
      have hbr : ∀ m, (revP R m).getLast? = some (a m) := fun m => by
        simp only [revP, List.getLast?_reverse]; exact ha m
      refine link_core G hG (revP R) b a hRr har hbr i l' (Ne.symm hl') x1
        (by simpa [revP] using hx1i) hx1b ℓ q hq (by rw [pverts_rev]; exact hqK) hqℓ
        (fun t h1 h2 m hm y hy => hmin' t h1 h2 m hm y (by simpa [revP] using hy))
        i' j' hij hil' hjl' e1 e2 k hk hka hwk ?_
      intro k' hk' hk'a hadj
      rcases hrest (q 0) hvf k' hk' hk'a hadj with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h

end SPGT.S10A3

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G)
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hmaj : ∀ v ∈ F, ¬ IsMajor G a b v) (i : Fin 3) (x1 : V)
    (hx1 : x1 ∈ attach G (pverts R) F) (hx1i : x1 ∈ R i) (hx1a : x1 ≠ a i) (hx1b : x1 ≠ b i)
    (x2 : V) (hx2 : x2 ∈ attach G (pverts R) F) (hx2i : x2 ∉ R i) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out4At G R a i f ∨ Out4At G (revP R) b i f) :=
  SPGT.S10A3.main G hG R a b hR ha hb hnd F hFK hF hmaj i x1 hx1 hx1i hx1a hx1b x2 hx2 hx2i
