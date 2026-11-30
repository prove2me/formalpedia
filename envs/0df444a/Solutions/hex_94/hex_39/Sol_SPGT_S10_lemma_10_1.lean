-- Prove2me | solution 1 for SPGT.S10.lemma_10_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:08.573793+00:00
-- url     : https://prove2.me/submissions/df87a110-d500-4df4-bf98-31ce0abb2612

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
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
  obtain ⟨ti, hRi, hti, -, htil, htimem⟩ := tail_facts (hR.1 i).1 (hR.1 i).2 (ha i) (hb i)
  have hx1t : x1 ∈ ti := (htimem x1).mpr ⟨hx1i, hx1a⟩
  have hbit : b i ∈ ti := mem_of_last htil
  have hrti : ∀ x ∈ ti, ∀ y ∈ ti, (SPGT.RR.Hgraph G S).Reachable x y :=
    reach_chain (fun x hx => (hSmem x).mpr (Or.inr ((htimem x).mp hx))) (ip_chain hti)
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
  obtain ⟨tl, hRl, htl, -, htll, htlmem⟩ := tail_facts (hR.1 l).1 (hR.1 l).2 (ha l) (hb l)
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
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
section idx
variable [DecidableEq V]
theorem ix_lt {L : List V} {x : V} (h : x ∈ L) : L.idxOf x < L.length :=
  List.idxOf_lt_length_of_mem h
theorem ix_get {L : List V} {x : V} (h : x ∈ L) : L[L.idxOf x]'(ix_lt h) = x :=
  List.getElem_idxOf _
theorem ix_inj {L : List V} {x y : V} (hx : x ∈ L) (hy : y ∈ L) (h : L.idxOf x = L.idxOf y) :
    x = y := by
  rw [← ix_get hx, ← ix_get hy]
  simp only [h]
theorem ix_getElem {L : List V} (hnd : L.Nodup) (i : ℕ) (hi : i < L.length) :
    L.idxOf L[i] = i := hnd.idxOf_getElem i hi
theorem adj_ix {G : SimpleGraph V} {L : List V} (hL : IsInducedPath G L) {x y : V} (hx : x ∈ L)
    (hy : y ∈ L) : G.Adj x y ↔ L.idxOf x + 1 = L.idxOf y ∨ L.idxOf y + 1 = L.idxOf x := by
  have := hL.2.2 ⟨_, ix_lt hx⟩ ⟨_, ix_lt hy⟩
  simp only [List.get_eq_getElem, List.getElem_idxOf] at this
  exact this
theorem ix_head {L : List V} {h : V} (hh : L.head? = some h) : L.idxOf h = 0 := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
  simp
theorem ix_last {L : List V} (hnd : L.Nodup) {z : V} (hz : L.getLast? = some z) :
    L.idxOf z = L.length - 1 := by
  have hne : L ≠ [] := by rintro rfl; simp at hz
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rw [← Option.some_inj.mp hz]
  exact ix_getElem hnd _ _
theorem ix_rev {L : List V} (hnd : L.Nodup) {x : V} (hx : x ∈ L) :
    L.reverse.idxOf x = L.length - 1 - L.idxOf x := by
  have hx' : x ∈ L.reverse := List.mem_reverse.mpr hx
  have h4 : L.reverse.idxOf x < L.length := by simpa using ix_lt hx'
  have h2 := ix_get hx'
  rw [List.getElem_reverse] at h2
  have h3 := ix_getElem hnd (L.length - 1 - L.reverse.idxOf x) (by omega)
  rw [h2] at h3
  omega
end idx
theorem reach_seg {G : SimpleGraph V} {T : Finset V} {L : List V} (hL : IsInducedPath G L)
    (i j : ℕ) (hij : i ≤ j) (hj : j < L.length)
    (hT : ∀ k (hk : k < L.length), i ≤ k → k ≤ j → L[k] ∈ T) :
    (SPGT.RR.Hgraph G T).Reachable (L[i]'(by omega)) L[j] := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hin : i = n + 1
    · subst hin; rfl
    · refine (ih (by omega) (by omega) (fun k hk h1 h2 => hT k hk h1 (by omega))).trans
        (SimpleGraph.Adj.reachable ?_)
      exact ⟨ip_chain hL n hj, hT n (by omega) (by omega) (by omega), hT (n + 1) hj (by omega) le_rfl⟩
theorem reach_ix [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {L : List V}
    (hL : IsInducedPath G L) {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (hT : ∀ z ∈ L, min (L.idxOf x) (L.idxOf y) ≤ L.idxOf z →
      L.idxOf z ≤ max (L.idxOf x) (L.idxOf y) → z ∈ T) :
    (SPGT.RR.Hgraph G T).Reachable x y := by
  have hT' : ∀ i j (hij : i ≤ j) (hj : j < L.length),
      min (L.idxOf x) (L.idxOf y) ≤ i → j ≤ max (L.idxOf x) (L.idxOf y) →
      (SPGT.RR.Hgraph G T).Reachable (L[i]'(by omega)) L[j] := by
    intro i j hij hj h1 h2
    refine reach_seg hL i j hij hj (fun k hk hk1 hk2 => ?_)
    refine hT _ (List.getElem_mem hk) ?_ ?_ <;> rw [ix_getElem hL.2.1] <;> omega
  rcases le_total (L.idxOf x) (L.idxOf y) with h | h
  · have := hT' _ _ h (ix_lt hy) (by omega) (by omega)
    simpa only [List.getElem_idxOf] using this
  · have := hT' _ _ h (ix_lt hx) (by omega) (by omega)
    simpa only [List.getElem_idxOf] using this.symm
theorem link_sets [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (v : V)
    (S0 S1 S2 : Finset V) (t0 t1 t2 : V) (h0 : t0 ∈ S0) (h1 : t1 ∈ S1) (h2 : t2 ∈ S2)
    (d01 : ∀ x ∈ S0, x ∉ S1) (d02 : ∀ x ∈ S0, x ∉ S2) (d12 : ∀ x ∈ S1, x ∉ S2)
    (c01 : ∀ x ∈ S0, ∀ y ∈ S1, (G.Adj x y ↔ x = t0 ∧ y = t1))
    (c02 : ∀ x ∈ S0, ∀ y ∈ S2, (G.Adj x y ↔ x = t0 ∧ y = t2))
    (c12 : ∀ x ∈ S1, ∀ y ∈ S2, (G.Adj x y ↔ x = t1 ∧ y = t2))
    (r0 : ∃ s ∈ S0, G.Adj v s ∧ (SPGT.RR.Hgraph G S0).Reachable t0 s)
    (r1 : ∃ s ∈ S1, G.Adj v s ∧ (SPGT.RR.Hgraph G S1).Reachable t1 s)
    (r2 : ∃ s ∈ S2, G.Adj v s ∧ (SPGT.RR.Hgraph G S2).Reachable t2 s) :
    (G.Adj v t0 ∧ G.Adj v t1) ∨ (G.Adj v t0 ∧ G.Adj v t2) ∨ (G.Adj v t1 ∧ G.Adj v t2) := by
  obtain ⟨s0, hs0, hv0, hr0⟩ := r0
  obtain ⟨s1, hs1, hv1, hr1⟩ := r1
  obtain ⟨s2, hs2, hv2, hr2⟩ := r2
  obtain ⟨Q0, q0, e0, l0, m0⟩ := ipath_of_reach h0 hs0 hr0
  obtain ⟨Q1, q1, e1, l1, m1⟩ := ipath_of_reach h1 hs1 hr1
  obtain ⟨Q2, q2, e2, l2, m2⟩ := ipath_of_reach h2 hs2 hr2
  exact l24 G hG v Q0 Q1 Q2 t0 t1 t2 q0 q1 q2 e0 e1 e2
    (fun x hx hx' => d01 x (m0 x hx) (m1 x hx'))
    (fun x hx hx' => d02 x (m0 x hx) (m2 x hx'))
    (fun x hx hx' => d12 x (m1 x hx) (m2 x hx'))
    (fun x hx y hy => c01 x (m0 x hx) y (m1 y hy))
    (fun x hx y hy => c02 x (m0 x hx) y (m2 y hy))
    (fun x hx y hy => c12 x (m1 x hx) y (m2 y hy))
    ⟨s0, mem_of_last l0, hv0⟩ ⟨s1, mem_of_last l1, hv1⟩ ⟨s2, mem_of_last l2, hv2⟩
theorem hole2 {G : SimpleGraph V} (hG : IsBerge G) {L1 L2 : List V} (h1 : IsInducedPath G L1)
    (h2 : IsInducedPath G L2) {x1 z1 x2 z2 : V} (e1 : L1.head? = some x1)
    (f1 : L1.getLast? = some z1) (e2 : L2.head? = some x2) (f2 : L2.getLast? = some z2)
    (hd : ∀ x ∈ L1, x ∉ L2)
    (hc : ∀ x ∈ L1, ∀ y ∈ L2, (G.Adj x y ↔ (x = z1 ∧ y = x2) ∨ (x = x1 ∧ y = z2)))
    (h4 : 4 ≤ L1.length + L2.length) : Even (L1.length + L2.length) := by
  have hp1 : 0 < L1.length := List.length_pos_iff.mpr h1.1
  have hp2 : 0 < L2.length := List.length_pos_iff.mpr h2.1
  have I1 := SPGT.RR.IP_of_isInducedPath h1 x1
  have I2 := SPGT.RR.IP_of_isInducedPath h2 x2
  have g1 : ∀ i (hi : i ≤ L1.length - 1), L1.getD i x1 = L1[i]'(by omega) := fun i hi =>
    SPGT.RR.getD_eq_getElem' x1 (by omega)
  have g2 : ∀ i (hi : i ≤ L2.length - 1), L2.getD i x2 = L2[i]'(by omega) := fun i hi =>
    SPGT.RR.getD_eq_getElem' x2 (by omega)
  have hx1 : L1[0]'hp1 = x1 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp1] at e1; exact Option.some_inj.mp e1
  have hz1 : L1[L1.length - 1]'(by omega) = z1 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at f1
    exact Option.some_inj.mp f1
  have hx2 : L2[0]'hp2 = x2 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp2] at e2; exact Option.some_inj.mp e2
  have hz2 : L2[L2.length - 1]'(by omega) = z2 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at f2
    exact Option.some_inj.mp f2
  have key := SPGT.RR.hole_of_append I1 I2 (fun i j hi hj => by
      rw [g1 i hi, g2 j hj]
      intro h
      exact hd _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _))
    (fun i j hi hj => by
      rw [g1 i hi, g2 j hj, hc _ (List.getElem_mem _) _ (List.getElem_mem _), ← hz1, ← hx2,
        ← hx1, ← hz2]
      simp only [h1.2.1.getElem_inj_iff, h2.2.1.getElem_inj_iff]) (by omega)
  have := key.even hG.1
  have e : L1.length - 1 + (L2.length - 1) + 2 = L1.length + L2.length := by omega
  rw [e] at this
  exact this
theorem conn_list {G : SimpleGraph V} {L : List V} (hL : IsInducedPath G L) :
    IsConnectedSet G {v | v ∈ L} := by
  have key : ∀ k (hk : k < L.length), (G.induce {v | v ∈ L}).Reachable
      ⟨L[0]'(by omega), List.getElem_mem _⟩ ⟨L[k], List.getElem_mem _⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ n ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ip_chain hL n hk
  rintro u hu w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  exact (key i hi).symm.trans (key j hj)
theorem rev_mem {R : Fin 3 → List V} {i : Fin 3} {x : V} : x ∈ revP R i ↔ x ∈ R i := by
  simp [revP]
theorem rev_head {R : Fin 3 → List V} {b : Fin 3 → V} (hb : ∀ i, (R i).getLast? = some (b i)) :
    ∀ i, (revP R i).head? = some (b i) := fun i => by
  simp only [revP, List.head?_reverse]; exact hb i
theorem rev_last {R : Fin 3 → List V} {a : Fin 3 → V} (ha : ∀ i, (R i).head? = some (a i)) :
    ∀ i, (revP R i).getLast? = some (a i) := fun i => by
  simp only [revP, List.getLast?_reverse]; exact ha i
theorem revrev (R : Fin 3 → List V) : revP (revP R) = R := by
  funext i; simp [revP]
theorem major_rev {G : SimpleGraph V} {a b : Fin 3 → V} {v : V} :
    IsMajor G b a v ↔ IsMajor G a b v := by
  unfold IsMajor Saturates; exact And.comm
theorem local_rev {R : Fin 3 → List V} {a b : Fin 3 → V} {X : Set V} :
    IsLocal (revP R) b a X ↔ IsLocal R a b X := by
  unfold IsLocal
  simp only [rev_mem]
  tauto
theorem out_rev {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} {f : List V}
    (hf : IsInducedPath G f)
    (h : Out1 G (revP R) f ∨ Out2 G (revP R) b a f ∨ Out3 G (revP R) b a f ∨
      Out4 G (revP R) b a f) :
    ∃ f', IsInducedPath G f' ∧ (∀ v, v ∈ f' ↔ v ∈ f) ∧
      (Out1 G R f' ∨ Out2 G R a b f' ∨ Out3 G R a b f' ∨ Out4 G R a b f') := by
  rcases h with ⟨i, j, t, s, hij, ht, hs, hO⟩ | ⟨hl, hO⟩ | ⟨hl, i, j, hij, hO⟩ | ⟨l, hO⟩
  · refine ⟨f, hf, fun v => Iff.rfl, Or.inl ⟨i, j, (R i).length - 2 - t, (R j).length - 2 - s,
      hij, ?_, ?_, ?_⟩⟩
    · simp [revP] at ht; omega
    · simp [revP] at hs; omega
    · intro v hv k hk
      rw [hO v hv k (by rw [pverts_rev]; exact hk)]
      simp only [revP] at ht hs ⊢
      simp only [List.length_reverse] at ht hs
      rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
        List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
      have e1 : (R i).length - 1 - t = (R i).length - 2 - t + 1 := by omega
      have e2 : (R i).length - 1 - (t + 1) = (R i).length - 2 - t := by omega
      have e3 : (R j).length - 1 - s = (R j).length - 2 - s + 1 := by omega
      have e4 : (R j).length - 1 - (s + 1) = (R j).length - 2 - s := by omega
      rw [e1, e2, e3, e4]
      tauto
  · refine ⟨f.reverse, ip_reverse hf, fun v => List.mem_reverse, Or.inr (Or.inl ⟨by simpa using hl, ?_⟩)⟩
    intro v hv k hk
    rw [hO v (List.mem_reverse.mp hv) k (by rw [pverts_rev]; exact hk), List.head?_reverse,
      List.getLast?_reverse]
    tauto
  · refine ⟨f.reverse, ip_reverse hf, fun v => List.mem_reverse,
      Or.inr (Or.inr (Or.inl ⟨by simpa using hl, i, j, hij, ?_⟩))⟩
    intro v hv k hk
    rw [hO v (List.mem_reverse.mp hv) k (by rw [pverts_rev]; exact hk), List.head?_reverse,
      List.getLast?_reverse]
    tauto
  · refine ⟨f, hf, fun v => Iff.rfl, Or.inr (Or.inr (Or.inr ⟨l, ?_⟩))⟩
    rw [revrev] at hO
    tauto
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem hadj_reach {G : SimpleGraph V} {T : Finset V} {x y : V} (h : G.Adj x y) (hx : x ∈ T)
    (hy : y ∈ T) : (SPGT.RR.Hgraph G T).Reachable x y :=
  SimpleGraph.Adj.reachable (G := SPGT.RR.Hgraph G T) ⟨h, hx, hy⟩
theorem consec [DecidableEq V] {G : SimpleGraph V} {L : List V} (hL : IsInducedPath G L) {w : V}
    (two : ∃ c d, c ≠ d ∧ c ∈ L ∧ d ∈ L ∧ G.Adj w c ∧ G.Adj w d)
    (pair : ∀ c ∈ L, ∀ d ∈ L, c ≠ d → G.Adj w c → G.Adj w d → G.Adj c d) :
    ∃ t, t + 1 < L.length ∧ ∀ k ∈ L, (G.Adj w k ↔ (L[t]? = some k ∨ L[t + 1]? = some k)) := by
  classical
  obtain ⟨c0, d0, hcd0, hc0, hd0, hwc0, hwd0⟩ := two
  let S := (L.toFinset.filter (fun x => G.Adj w x))
  have hS : S.Nonempty := ⟨c0, by simp [S, hc0, hwc0]⟩
  obtain ⟨c, hcS, hcmin⟩ := Finset.exists_min_image S (fun x => L.idxOf x) hS
  simp only [S, Finset.mem_filter, List.mem_toFinset] at hcS hcmin
  obtain ⟨hc, hwc⟩ := hcS
  obtain ⟨d, hd, hwd, hdc⟩ : ∃ d, d ∈ L ∧ G.Adj w d ∧ d ≠ c := by
    by_cases h : c0 = c
    · exact ⟨d0, hd0, hwd0, fun h' => hcd0 (h.trans h'.symm)⟩
    · exact ⟨c0, hc0, hwc0, h⟩
  have hcdadj := pair c hc d hd (Ne.symm hdc) hwc hwd
  have hle := hcmin d ⟨hd, hwd⟩
  have hne : L.idxOf d ≠ L.idxOf c := fun h => hdc (ix_inj hd hc h)
  have hdix : L.idxOf d = L.idxOf c + 1 := by
    rw [adj_ix hL hc hd] at hcdadj; omega
  refine ⟨L.idxOf c, by have := ix_lt hd; omega, ?_⟩
  intro k hk
  rw [← hdix, List.getElem?_idxOf hc, List.getElem?_idxOf hd]
  constructor
  · intro hwk
    by_contra hcon
    simp only [Option.some.injEq, not_or] at hcon
    have hkc : k ≠ c := fun h => hcon.1 h.symm
    have hkd : k ≠ d := fun h => hcon.2 h.symm
    have h1 := pair c hc k hk (Ne.symm hkc) hwc hwk
    have hle' := hcmin k ⟨hk, hwk⟩
    rw [adj_ix hL hc hk] at h1
    have : L.idxOf k ≠ L.idxOf c := fun h => hkc (ix_inj hk hc h)
    have : L.idxOf k ≠ L.idxOf d := fun h => hkd (ix_inj hk hd h)
    omega
  · rintro (h | h) <;> simp only [Option.some.injEq] at h <;> subst h <;> assumption
theorem uniq_core [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p q : Fin 3) (hpq : p ≠ q) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn)
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q))
    (u : V) (hu1 : u ∈ R p) (hu : ∀ k ∈ R p, (G.Adj f1 k ↔ k = u)) (hua : u ≠ a p)
    (k2 : V) (hk2 : k2 ∈ R q) (hk2b : k2 ≠ b q) (hfk2 : G.Adj fn k2) : False := by
  classical
  obtain ⟨r, hrp, hrq⟩ := third p q hpq
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hab : ∀ m, a m ≠ b m := fun m => head_ne_last (hR.1 m).1 (hR.1 m).2 (ha m) (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have ip0 : ∀ m, (R m).idxOf (a m) = 0 := fun m => ix_head (ha m)
  have ipl : ∀ m, (R m).idxOf (b m) = (R m).length - 1 := fun m => ix_last (hR.1 m).1.2.1 (hb m)
  have ixlt : ∀ m, ∀ x ∈ R m, (R m).idxOf x < (R m).length := fun m x hx => ix_lt hx
  have hu0 : 0 < (R p).idxOf u := by
    rcases Nat.eq_zero_or_pos ((R p).idxOf u) with h | h
    · exact absurd (ix_inj hu1 (haR p) (h.trans (ip0 p).symm)) hua
    · exact h
  have hk2l : (R q).idxOf k2 < (R q).length - 1 := by
    have := ixlt q k2 hk2
    have : (R q).idxOf k2 ≠ (R q).length - 1 := fun h => hk2b (ix_inj hk2 (hbR q) (h.trans (ipl q).symm))
    omega
  have hfu : G.Adj f1 u := (hu u hu1).mpr rfl
  have f1P : f1 ∈ P := mem_of_head h1
  have fnP : fn ∈ P := mem_of_last hn
  let S1 := Finset.univ.filter (fun x => x ∈ R p ∧ (R p).idxOf x < (R p).idxOf u)
  let S2 := Finset.univ.filter (fun x => (x ∈ R q ∧ x ≠ b q) ∨ x ∈ P)
  let S3 := Finset.univ.filter (fun x => x ∈ R r ∨ (x ∈ R p ∧ (R p).idxOf u < (R p).idxOf x))
  have m1 : ∀ x, x ∈ S1 ↔ x ∈ R p ∧ (R p).idxOf x < (R p).idxOf u := fun x => by simp [S1]
  have m2 : ∀ x, x ∈ S2 ↔ (x ∈ R q ∧ x ≠ b q) ∨ x ∈ P := fun x => by simp [S2]
  have m3 : ∀ x, x ∈ S3 ↔ x ∈ R r ∨ (x ∈ R p ∧ (R p).idxOf u < (R p).idxOf x) := fun x => by
    simp [S3]
  have hPp : ∀ v ∈ P, ∀ x ∈ R p, G.Adj v x → x = u := by
    intro v hv x hx hvx
    rcases hE v hv x (hpv p x hx) hvx with ⟨rfl, -⟩ | ⟨-, hxq⟩
    · exact (hu x hx).mp hvx
    · exact absurd hxq (dis p q hpq x hx)
  have hPr : ∀ v ∈ P, ∀ x ∈ R r, ¬ G.Adj v x := by
    intro v hv x hx hvx
    rcases hE v hv x (hpv r x hx) hvx with ⟨-, h⟩ | ⟨-, h⟩
    · exact dis r p hrp x hx h
    · exact dis r q hrq x hx h
  have res := link_sets G hG u S1 S2 S3 (a p) (a q) (a r)
    ((m1 _).mpr ⟨haR p, by rw [ip0]; exact hu0⟩) ((m2 _).mpr (Or.inl ⟨haR q, hab q⟩))
    ((m3 _).mpr (Or.inl (haR r)))
    (by
      intro x hx hx'
      rw [m1] at hx; rw [m2] at hx'
      rcases hx' with ⟨h, -⟩ | h
      · exact dis p q hpq x hx.1 h
      · exact hPK x h (hpv p x hx.1))
    (by
      intro x hx hx'
      rw [m1] at hx; rw [m3] at hx'
      rcases hx' with h | ⟨-, h⟩
      · exact dis p r (Ne.symm hrp) x hx.1 h
      · omega)
    (by
      intro x hx hx'
      rw [m2] at hx; rw [m3] at hx'
      rcases hx with ⟨hxq, -⟩ | hxP
      · rcases hx' with h | ⟨h, -⟩
        · exact dis q r (Ne.symm hrq) x hxq h
        · exact dis q p (Ne.symm hpq) x hxq h
      · rcases hx' with h | ⟨h, -⟩
        · exact hPK x hxP (hpv r x h)
        · exact hPK x hxP (hpv p x h))
    (by
      intro x hx y hy
      rw [m1] at hx; rw [m2] at hy
      rcases hy with ⟨hyq, hyb⟩ | hyP
      · rw [pr_adj hR ha hb hpq hx.1 hyq]
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact h
          · exact absurd h hyb
        · exact Or.inl
      · constructor
        · intro hxy
          have := hPp y hyP x hx.1 hxy.symm
          subst this
          omega
        · rintro ⟨-, rfl⟩
          exact absurd (hpv q _ (haR q)) (hPK _ hyP))
    (by
      intro x hx y hy
      rw [m1] at hx; rw [m3] at hy
      rcases hy with hyr | ⟨hyp, hyu⟩
      · rw [pr_adj hR ha hb (Ne.symm hrp) hx.1 hyr]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact h
          · have := ixlt p u hu1
            rw [h, ipl] at hx
            omega
        · exact Or.inl
      · rw [adj_ix (hR.1 p).1 hx.1 hyp]
        constructor
        · intro h; omega
        · rintro ⟨-, rfl⟩; exact absurd hyp (dis r p hrp _ (haR r)))
    (by
      intro x hx y hy
      rw [m2] at hx; rw [m3] at hy
      rcases hx with ⟨hxq, hxb⟩ | hxP
      · rcases hy with hyr | ⟨hyp, hyu⟩
        · rw [pr_adj hR ha hb (Ne.symm hrq) hxq hyr]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hxb
          · exact Or.inl
        · rw [pr_adj hR ha hb (Ne.symm hpq) hxq hyp]
          constructor
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · rw [h, ip0] at hyu; omega
            · exact absurd h hxb
          · rintro ⟨-, rfl⟩; exact absurd hyp (dis r p hrp _ (haR r))
      · rcases hy with hyr | ⟨hyp, hyu⟩
        · constructor
          · intro h; exact absurd h (hPr x hxP y hyr)
          · rintro ⟨rfl, -⟩; exact absurd (hpv q _ (haR q)) (hPK _ hxP)
        · constructor
          · intro h
            have := hPp x hxP y hyp h
            subst this; omega
          · rintro ⟨rfl, -⟩; exact absurd (hpv q _ (haR q)) (hPK _ hxP))
    (by
      have hlt : (R p).idxOf u - 1 < (R p).length := by have := ixlt p u hu1; omega
      refine ⟨(R p)[(R p).idxOf u - 1], ?_, ?_, ?_⟩
      · rw [m1, ix_getElem (hR.1 p).1.2.1]; exact ⟨List.getElem_mem _, by omega⟩
      · rw [adj_ix (hR.1 p).1 hu1 (List.getElem_mem _), ix_getElem (hR.1 p).1.2.1]; omega
      · refine reach_ix (hR.1 p).1 (haR p) (List.getElem_mem _) ?_
        intro z hz h1 h2
        rw [m1]
        rw [ip0, ix_getElem (hR.1 p).1.2.1] at h2
        exact ⟨hz, by omega⟩)
    (by
      refine ⟨f1, (m2 _).mpr (Or.inr f1P), hfu.symm, ?_⟩
      have r1 : (SPGT.RR.Hgraph G S2).Reachable (a q) k2 := by
        refine reach_ix (hR.1 q).1 (haR q) hk2 ?_
        intro z hz h1 h2
        rw [m2]
        refine Or.inl ⟨hz, fun h => ?_⟩
        rw [h, ipl, ip0] at h2
        omega
      have r2 : (SPGT.RR.Hgraph G S2).Reachable k2 fn :=
        hadj_reach hfk2.symm ((m2 _).mpr (Or.inl ⟨hk2, hk2b⟩)) ((m2 _).mpr (Or.inr fnP))
      have r3 : (SPGT.RR.Hgraph G S2).Reachable fn f1 :=
        reach_chain (fun x hx => (m2 x).mpr (Or.inr hx)) (ip_chain hP) fn fnP f1 f1P
      exact r1.trans (r2.trans r3))
    (by
      have rr : (SPGT.RR.Hgraph G S3).Reachable (a r) (b r) :=
        reach_chain (fun x hx => (m3 x).mpr (Or.inl hx)) (ip_chain (hR.1 r).1) _ (haR r) _
          (hbR r)
      by_cases hub : u = b p
      · refine ⟨b r, (m3 _).mpr (Or.inl (hbR r)), ?_, rr⟩
        rw [pr_adj hR ha hb (Ne.symm hrp) hu1 (hbR r)]
        exact Or.inr ⟨hub, rfl⟩
      · have hul : (R p).idxOf u + 1 < (R p).length := by
          have := ixlt p u hu1
          have : (R p).idxOf u ≠ (R p).length - 1 := fun h => hub (ix_inj hu1 (hbR p) (h.trans (ipl p).symm))
          omega
        have hbp3 : b p ∈ S3 := (m3 _).mpr (Or.inr ⟨hbR p, by rw [ipl]; omega⟩)
        refine ⟨(R p)[(R p).idxOf u + 1], (m3 _).mpr (Or.inr ⟨List.getElem_mem _, by
          rw [ix_getElem (hR.1 p).1.2.1]; omega⟩), ?_, ?_⟩
        · rw [adj_ix (hR.1 p).1 hu1 (List.getElem_mem _), ix_getElem (hR.1 p).1.2.1]; omega
        · refine rr.trans ((hadj_reach ?_ ((m3 _).mpr (Or.inl (hbR r))) hbp3).trans ?_)
          · rw [pr_adj hR ha hb hrp (hbR r) (hbR p)]; exact Or.inr ⟨rfl, rfl⟩
          · refine reach_ix (hR.1 p).1 (hbR p) (List.getElem_mem _) ?_
            intro z hz h1 h2
            rw [m3]
            rw [ipl, ix_getElem (hR.1 p).1.2.1] at h1
            exact Or.inr ⟨hz, by omega⟩)
  have nq : ¬ G.Adj u (a q) := by
    rw [pr_adj hR ha hb hpq hu1 (haR q)]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hua h
    · exact hab q h
  have nr : ¬ G.Adj u (a r) := by
    rw [pr_adj hR ha hb (Ne.symm hrp) hu1 (haR r)]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hua h
    · exact hab r h
  rcases res with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact nq h
  · exact nr h
  · exact nq h
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem ext_core' [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p q : Fin 3) (hpq : p ≠ q) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn)
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q))
    (c d : V) (hc : c ∈ R p) (hd : d ∈ R p) (hlt : (R p).idxOf c < (R p).idxOf d)
    (hncd : ¬ G.Adj c d) (hfc : G.Adj f1 c) (hfd : G.Adj f1 d)
    (hA : ∀ i j, i ≠ j → G.Adj f1 (a i) → G.Adj f1 (a j) → False)
    (k2 : V) (hk2 : k2 ∈ R q) (hk2b : k2 ≠ b q) (hfk2 : G.Adj fn k2) : False := by
  classical
  obtain ⟨r, hrp, hrq⟩ := third p q hpq
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hab : ∀ m, a m ≠ b m := fun m => head_ne_last (hR.1 m).1 (hR.1 m).2 (ha m) (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have ip0 : ∀ m, (R m).idxOf (a m) = 0 := fun m => ix_head (ha m)
  have ipl : ∀ m, (R m).idxOf (b m) = (R m).length - 1 := fun m => ix_last (hR.1 m).1.2.1 (hb m)
  have ixlt : ∀ m, ∀ x ∈ R m, (R m).idxOf x < (R m).length := fun m x hx => ix_lt hx
  have hgap : (R p).idxOf c + 2 ≤ (R p).idxOf d := by
    rw [adj_ix (hR.1 p).1 hc hd] at hncd; omega
  have hk2l : (R q).idxOf k2 < (R q).length - 1 := by
    have := ixlt q k2 hk2
    have : (R q).idxOf k2 ≠ (R q).length - 1 := fun h => hk2b (ix_inj hk2 (hbR q) (h.trans (ipl q).symm))
    omega
  have f1P : f1 ∈ P := mem_of_head h1
  have fnP : fn ∈ P := mem_of_last hn
  let S1 := Finset.univ.filter (fun x => x ∈ R p ∧ (R p).idxOf x ≤ (R p).idxOf c)
  let S2 := Finset.univ.filter (fun x => (x ∈ R q ∧ x ≠ b q) ∨ (x ∈ P ∧ x ≠ f1))
  let S3 := Finset.univ.filter (fun x => x ∈ R r ∨ (x ∈ R p ∧ (R p).idxOf d ≤ (R p).idxOf x))
  have m1 : ∀ x, x ∈ S1 ↔ x ∈ R p ∧ (R p).idxOf x ≤ (R p).idxOf c := fun x => by simp [S1]
  have m2 : ∀ x, x ∈ S2 ↔ (x ∈ R q ∧ x ≠ b q) ∨ (x ∈ P ∧ x ≠ f1) := fun x => by simp [S2]
  have m3 : ∀ x, x ∈ S3 ↔ x ∈ R r ∨ (x ∈ R p ∧ (R p).idxOf d ≤ (R p).idxOf x) := fun x => by
    simp [S3]
  have hPo : ∀ v ∈ P, v ≠ f1 → ∀ m, m ≠ q → ∀ x ∈ R m, ¬ G.Adj v x := by
    intro v hv hvf m hmq x hx hvx
    rcases hE v hv x (hpv m x hx) hvx with ⟨h, -⟩ | ⟨-, h⟩
    · exact hvf h
    · exact dis m q hmq x hx h
  have res := link_sets G hG f1 S1 S2 S3 (a p) (a q) (a r)
    ((m1 _).mpr ⟨haR p, by rw [ip0]; omega⟩) ((m2 _).mpr (Or.inl ⟨haR q, hab q⟩))
    ((m3 _).mpr (Or.inl (haR r)))
    (by
      intro x hx hx'
      rw [m1] at hx; rw [m2] at hx'
      rcases hx' with ⟨h, -⟩ | ⟨h, -⟩
      · exact dis p q hpq x hx.1 h
      · exact hPK x h (hpv p x hx.1))
    (by
      intro x hx hx'
      rw [m1] at hx; rw [m3] at hx'
      rcases hx' with h | ⟨-, h⟩
      · exact dis p r (Ne.symm hrp) x hx.1 h
      · omega)
    (by
      intro x hx hx'
      rw [m2] at hx; rw [m3] at hx'
      rcases hx with ⟨hxq, -⟩ | ⟨hxP, -⟩
      · rcases hx' with h | ⟨h, -⟩
        · exact dis q r (Ne.symm hrq) x hxq h
        · exact dis q p (Ne.symm hpq) x hxq h
      · rcases hx' with h | ⟨h, -⟩
        · exact hPK x hxP (hpv r x h)
        · exact hPK x hxP (hpv p x h))
    (by
      intro x hx y hy
      rw [m1] at hx; rw [m2] at hy
      rcases hy with ⟨hyq, hyb⟩ | ⟨hyP, hyf⟩
      · rw [pr_adj hR ha hb hpq hx.1 hyq]
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact h
          · exact absurd h hyb
        · exact Or.inl
      · constructor
        · intro hxy
          exact absurd hxy.symm (hPo y hyP hyf p hpq x hx.1)
        · rintro ⟨-, rfl⟩
          exact absurd (hpv q _ (haR q)) (hPK _ hyP))
    (by
      intro x hx y hy
      rw [m1] at hx; rw [m3] at hy
      rcases hy with hyr | ⟨hyp, hyd⟩
      · rw [pr_adj hR ha hb (Ne.symm hrp) hx.1 hyr]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact h
          · have := ixlt p d hd
            rw [h, ipl] at hx
            omega
        · exact Or.inl
      · rw [adj_ix (hR.1 p).1 hx.1 hyp]
        constructor
        · intro h; omega
        · rintro ⟨-, rfl⟩; exact absurd hyp (dis r p hrp _ (haR r)))
    (by
      intro x hx y hy
      rw [m2] at hx; rw [m3] at hy
      rcases hx with ⟨hxq, hxb⟩ | ⟨hxP, hxf⟩
      · rcases hy with hyr | ⟨hyp, hyd⟩
        · rw [pr_adj hR ha hb (Ne.symm hrq) hxq hyr]
          constructor
          · rintro (h | ⟨h, -⟩)
            · exact h
            · exact absurd h hxb
          · exact Or.inl
        · rw [pr_adj hR ha hb (Ne.symm hpq) hxq hyp]
          constructor
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · rw [h, ip0] at hyd; omega
            · exact absurd h hxb
          · rintro ⟨-, rfl⟩; exact absurd hyp (dis r p hrp _ (haR r))
      · rcases hy with hyr | ⟨hyp, hyd⟩
        · constructor
          · intro h; exact absurd h (hPo x hxP hxf r hrq y hyr)
          · rintro ⟨rfl, -⟩; exact absurd (hpv q _ (haR q)) (hPK _ hxP)
        · constructor
          · intro h; exact absurd h (hPo x hxP hxf p hpq y hyp)
          · rintro ⟨rfl, -⟩; exact absurd (hpv q _ (haR q)) (hPK _ hxP))
    (by
      refine ⟨c, (m1 _).mpr ⟨hc, le_rfl⟩, hfc, ?_⟩
      refine reach_ix (hR.1 p).1 (haR p) hc ?_
      intro z hz h1 h2
      rw [m1]
      rw [ip0] at h2
      exact ⟨hz, by omega⟩)
    (by
      have r1 : (SPGT.RR.Hgraph G S2).Reachable (a q) k2 := by
        refine reach_ix (hR.1 q).1 (haR q) hk2 ?_
        intro z hz h1 h2
        rw [m2]
        refine Or.inl ⟨hz, fun h => ?_⟩
        rw [h, ipl, ip0] at h2
        omega
      by_cases hlen : P.length = 1
      · have hf1n : f1 = fn := by
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
          subst hx
          simp at h1 hn
          exact h1.symm.trans hn
        subst hf1n
        exact ⟨k2, (m2 _).mpr (Or.inl ⟨hk2, hk2b⟩), hfk2, r1⟩
      · have hl2 : 2 ≤ P.length := by
          have := List.length_pos_iff.mpr hP.1; omega
        have hP0 : P[0]'(by omega) = f1 := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
          exact Option.some_inj.mp h1
        have hfnf : fn ≠ f1 := (head_ne_last hP hl2 h1 hn).symm
        have hne1 : ∀ z ∈ P, 1 ≤ P.idxOf z → z ≠ f1 := by
          intro z hz h hzf
          rw [hzf, ← hP0, ix_getElem hP.2.1] at h
          omega
        refine ⟨P[1]'(by omega), (m2 _).mpr (Or.inr ⟨List.getElem_mem _,
          hne1 _ (List.getElem_mem _) (by rw [ix_getElem hP.2.1])⟩), ?_, ?_⟩
        · have := ip_chain hP 0 (by omega)
          rwa [hP0] at this
        · refine r1.trans ((hadj_reach hfk2.symm ((m2 _).mpr (Or.inl ⟨hk2, hk2b⟩))
            ((m2 _).mpr (Or.inr ⟨fnP, hfnf⟩))).trans ?_)
          refine reach_ix hP fnP (List.getElem_mem _) ?_
          intro z hz h1' h2'
          rw [ix_getElem hP.2.1] at h1'
          have := ix_last hP.2.1 hn
          rw [m2]
          exact Or.inr ⟨hz, hne1 z hz (by omega)⟩)
    (by
      have rr : (SPGT.RR.Hgraph G S3).Reachable (a r) (b r) :=
        reach_chain (fun x hx => (m3 x).mpr (Or.inl hx)) (ip_chain (hR.1 r).1) _ (haR r) _
          (hbR r)
      have hbp3 : b p ∈ S3 := (m3 _).mpr (Or.inr ⟨hbR p, by rw [ipl]; have := ixlt p d hd; omega⟩)
      refine ⟨d, (m3 _).mpr (Or.inr ⟨hd, le_rfl⟩), hfd, ?_⟩
      refine rr.trans ((hadj_reach ?_ ((m3 _).mpr (Or.inl (hbR r))) hbp3).trans ?_)
      · rw [pr_adj hR ha hb hrp (hbR r) (hbR p)]; exact Or.inr ⟨rfl, rfl⟩
      · refine reach_ix (hR.1 p).1 (hbR p) hd ?_
        intro z hz h1 h2
        rw [m3]
        have e1 := ipl p
        have e2 := ixlt p d hd
        have e3 := ixlt p z hz
        exact Or.inr ⟨hz, by omega⟩)
  rcases res with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hA p q hpq h h'
  · exact hA p r (Ne.symm hrp) h h'
  · exact hA q r (Ne.symm hrq) h h'
theorem ext_core [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p q : Fin 3) (hpq : p ≠ q) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn)
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q))
    (c d : V) (hc : c ∈ R p) (hd : d ∈ R p) (hcd : c ≠ d)
    (hncd : ¬ G.Adj c d) (hfc : G.Adj f1 c) (hfd : G.Adj f1 d)
    (hA : ∀ i j, i ≠ j → G.Adj f1 (a i) → G.Adj f1 (a j) → False)
    (k2 : V) (hk2 : k2 ∈ R q) (hk2b : k2 ≠ b q) (hfk2 : G.Adj fn k2) : False := by
  have hne : (R p).idxOf c ≠ (R p).idxOf d := fun h => hcd (ix_inj hc hd h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ext_core' G hG R a b hR ha hb p q hpq P hP hPK f1 fn h1 hn hE c d hc hd h hncd hfc hfd
      hA k2 hk2 hk2b hfk2
  · exact ext_core' G hG R a b hR ha hb p q hpq P hP hPK f1 fn h1 hn hE d c hd hc h
      (fun h' => hncd h'.symm) hfd hfc hA k2 hk2 hk2b hfk2
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem hE_rev {G : SimpleGraph V} {R : Fin 3 → List V} {P : List V} {f1 fn : V} {p q : Fin 3}
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q)) :
    ∀ v ∈ P, ∀ k ∈ pverts (revP R), G.Adj v k →
      (v = f1 ∧ k ∈ revP R p) ∨ (v = fn ∧ k ∈ revP R q) := by
  intro v hv k hk h
  rw [pverts_rev] at hk
  simpa only [rev_mem] using hE v hv k hk h
theorem two_nbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p q : Fin 3) (hpq : p ≠ q) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn)
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q))
    (hp1 : ∃ k ∈ R p, G.Adj f1 k) (hq1 : ∃ k ∈ R q, G.Adj fn k)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P})) :
    ∃ c d, c ≠ d ∧ c ∈ R p ∧ d ∈ R p ∧ G.Adj f1 c ∧ G.Adj f1 d := by
  by_contra H
  have H' : ∀ c d, c ≠ d → c ∈ R p → d ∈ R p → G.Adj f1 c → G.Adj f1 d → False :=
    fun c d h1 h2 h3 h4 h5 => H ⟨c, d, h1, h2, h3, h4, h5⟩
  have hab : ∀ m, a m ≠ b m := fun m => head_ne_last (hR.1 m).1 (hR.1 m).2 (ha m) (hb m)
  obtain ⟨u, hu1, hfu⟩ := hp1
  have hu : ∀ k ∈ R p, (G.Adj f1 k ↔ k = u) := fun k hk =>
    ⟨fun h => by by_contra hne; exact H' k u hne hk hu1 h hfu, fun h => h ▸ hfu⟩
  obtain ⟨k0, hk0, hfk0⟩ := hq1
  by_cases hA : u ≠ a p ∧ ∃ k2 ∈ R q, k2 ≠ b q ∧ G.Adj fn k2
  · obtain ⟨hua, k2, hk2, hk2b, hfk2⟩ := hA
    exact uniq_core G hG R a b hR ha hb p q hpq P hP hPK f1 fn h1 hn hE u hu1 hu hua k2 hk2 hk2b
      hfk2
  by_cases hB : u ≠ b p ∧ ∃ k2 ∈ R q, k2 ≠ a q ∧ G.Adj fn k2
  · obtain ⟨hub, k2, hk2, hk2a, hfk2⟩ := hB
    exact uniq_core G hG (revP R) b a (prism_rev hR) (rev_head hb) (rev_last ha) p q hpq P hP
      (by rw [pverts_rev]; exact hPK) f1 fn h1 hn (hE_rev hE) u (rev_mem.mpr hu1)
      (fun k hk => hu k (rev_mem.mp hk)) hub k2 (rev_mem.mpr hk2) hk2a hfk2
  have hA' : u ≠ a p → ∀ k2 ∈ R q, G.Adj fn k2 → k2 = b q := fun h k2 hk2 hf => by
    by_contra hne; exact hA ⟨h, k2, hk2, hne, hf⟩
  have hB' : u ≠ b p → ∀ k2 ∈ R q, G.Adj fn k2 → k2 = a q := fun h k2 hk2 hf => by
    by_contra hne; exact hB ⟨h, k2, hk2, hne, hf⟩
  apply hloc
  by_cases hua : u = a p
  · have hub : u ≠ b p := hua ▸ hab p
    refine Or.inr (Or.inl ?_)
    rintro x ⟨hxK, v, hv, hvx⟩
    rcases hE v hv x hxK hvx with ⟨rfl, hxp⟩ | ⟨rfl, hxq⟩
    · exact ⟨p, (((hu x hxp).mp hvx).trans hua).symm⟩
    · exact ⟨q, (hB' hub x hxq hvx).symm⟩
  · have hk0b := hA' hua k0 hk0 hfk0
    have hub : u = b p := by
      by_contra hub
      exact hab q ((hB' hub k0 hk0 hfk0).symm.trans hk0b)
    refine Or.inr (Or.inr ?_)
    rintro x ⟨hxK, v, hv, hvx⟩
    rcases hE v hv x hxK hvx with ⟨rfl, hxp⟩ | ⟨rfl, hxq⟩
    · exact ⟨p, (((hu x hxp).mp hvx).trans hub).symm⟩
    · exact ⟨q, (hA' hua x hxq hvx).symm⟩
theorem pair_nbrs [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p q : Fin 3) (hpq : p ≠ q) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn)
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q))
    (hmaj1 : ¬ IsMajor G a b f1)
    (two2 : ∃ c d, c ≠ d ∧ c ∈ R q ∧ d ∈ R q ∧ G.Adj fn c ∧ G.Adj fn d) :
    ∀ c ∈ R p, ∀ d ∈ R p, c ≠ d → G.Adj f1 c → G.Adj f1 d → G.Adj c d := by
  intro c hc d hd hcd hfc hfd
  by_contra hncd
  obtain ⟨c2, d2, hcd2, hc2, hd2, hfc2, hfd2⟩ := two2
  have other : ∀ z, ∃ k2 ∈ R q, k2 ≠ z ∧ G.Adj fn k2 := fun z => by
    by_cases h : c2 = z
    · exact ⟨d2, hd2, fun h' => hcd2 (h.trans h'.symm), hfd2⟩
    · exact ⟨c2, hc2, h, hfc2⟩
  by_cases hA : ∃ i j, i ≠ j ∧ G.Adj f1 (a i) ∧ G.Adj f1 (a j)
  · have hB : ∀ i j, i ≠ j → G.Adj f1 (b i) → G.Adj f1 (b j) → False :=
      fun i j hij h1 h2 => hmaj1 ⟨hA, i, j, hij, h1, h2⟩
    obtain ⟨k2, hk2, hk2a, hfk2⟩ := other (a q)
    exact ext_core G hG (revP R) b a (prism_rev hR) (rev_head hb) (rev_last ha) p q hpq P hP
      (by rw [pverts_rev]; exact hPK) f1 fn h1 hn (hE_rev hE) c d (rev_mem.mpr hc)
      (rev_mem.mpr hd) hcd hncd hfc hfd hB k2 (rev_mem.mpr hk2) hk2a hfk2
  · have hA' : ∀ i j, i ≠ j → G.Adj f1 (a i) → G.Adj f1 (a j) → False :=
      fun i j hij h1 h2 => hA ⟨i, j, hij, h1, h2⟩
    obtain ⟨k2, hk2, hk2b, hfk2⟩ := other (b q)
    exact ext_core G hG R a b hR ha hb p q hpq P hP hPK f1 fn h1 hn hE c d hc hd hcd hncd hfc
      hfd hA' k2 hk2 hk2b hfk2
theorem fin_case [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p q : Fin 3) (hpq : p ≠ q) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn)
    (hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k → (v = f1 ∧ k ∈ R p) ∨ (v = fn ∧ k ∈ R q))
    (hmajP : ∀ v ∈ P, ¬ IsMajor G a b v)
    (hp1 : ∃ k ∈ R p, G.Adj f1 k) (hq1 : ∃ k ∈ R q, G.Adj fn k)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P})) :
    ∃ t s, Out1At G R p q t s P := by
  have f1P : f1 ∈ P := mem_of_head h1
  have fnP : fn ∈ P := mem_of_last hn
  have two1 := two_nbrs G hG R a b hR ha hb p q hpq P hP hPK f1 fn h1 hn hE hp1 hq1 hloc
  have hE' : ∀ v ∈ P.reverse, ∀ k ∈ pverts R, G.Adj v k →
      (v = fn ∧ k ∈ R q) ∨ (v = f1 ∧ k ∈ R p) :=
    fun v hv k hk h => (hE v (List.mem_reverse.mp hv) k hk h).symm
  have hloc' : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P.reverse}) := by
    simpa only [List.mem_reverse] using hloc
  have hPK' : ∀ v ∈ P.reverse, v ∉ pverts R := fun v hv => hPK v (List.mem_reverse.mp hv)
  have h1' : P.reverse.head? = some fn := by rw [List.head?_reverse]; exact hn
  have hn' : P.reverse.getLast? = some f1 := by rw [List.getLast?_reverse]; exact h1
  have two2 := two_nbrs G hG R a b hR ha hb q p (Ne.symm hpq) P.reverse (ip_reverse hP) hPK' fn f1
    h1' hn' hE' hq1 hp1 hloc'
  have pair1 := pair_nbrs G hG R a b hR ha hb p q hpq P hP hPK f1 fn h1 hn hE (hmajP f1 f1P) two2
  have pair2 := pair_nbrs G hG R a b hR ha hb q p (Ne.symm hpq) P.reverse (ip_reverse hP) hPK' fn f1
    h1' hn' hE' (hmajP fn fnP) two1
  obtain ⟨t, ht, ht'⟩ := consec (hR.1 p).1 two1 pair1
  obtain ⟨s, hs, hs'⟩ := consec (hR.1 q).1 two2 pair2
  refine ⟨t, s, hpq, ht, hs, ?_⟩
  intro v hv k hk
  constructor
  · intro hvk
    rcases hE v hv k hk hvk with ⟨rfl, hkp⟩ | ⟨rfl, hkq⟩
    · exact Or.inl ⟨h1, (ht' k hkp).mp hvk⟩
    · exact Or.inr ⟨hn, (hs' k hkq).mp hvk⟩
  · rintro (⟨hv1, hk1⟩ | ⟨hvn, hkn⟩)
    · have e : v = f1 := Option.some_inj.mp (hv1.symm.trans h1)
      subst e
      have hkp : k ∈ R p := by rcases hk1 with h | h <;> exact List.mem_of_getElem? h
      exact (ht' k hkp).mpr hk1
    · have e : v = fn := Option.some_inj.mp (hvn.symm.trans hn)
      subst e
      have hkq : k ∈ R q := by rcases hkn with h | h <;> exact List.mem_of_getElem? h
      exact (hs' k hkq).mpr hkn
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem fin3all : ∀ p q r t : Fin 3, p ≠ q → r ≠ p → r ≠ q → t = p ∨ t = q ∨ t = r := by decide
theorem idx_a {G : SimpleGraph V} {R : Fin 3 → List V} {a : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) {t m : Fin 3} (h : a t ∈ R m) : t = m := by
  by_contra hne
  exact hR.2.1 t m hne _ (mem_of_head (ha t)) h
theorem idx_b {G : SimpleGraph V} {R : Fin 3 → List V} {b : Fin 3 → V} (hR : IsPrism G R)
    (hb : ∀ i, (R i).getLast? = some (b i)) {t m : Fin 3} (h : b t ∈ R m) : t = m := by
  by_contra hne
  exact hR.2.1 t m hne _ (mem_of_last (hb t)) h
theorem reach_pre [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {L : List V}
    (hL : IsInducedPath G L) {h z x : V} (hh : L.head? = some h) (hz : L.getLast? = some z)
    (hx : x ∈ L) (hxz : x ≠ z) (hT : ∀ y ∈ L, y ≠ z → y ∈ T) :
    (SPGT.RR.Hgraph G T).Reachable h x := by
  have hhL := mem_of_head hh
  refine reach_ix hL hhL hx ?_
  intro y hy h1 h2
  refine hT y hy (fun hyz => ?_)
  have e1 := ix_head hh
  have e2 := ix_last hL.2.1 hz
  have e3 : L.idxOf x ≠ L.idxOf z := fun h => hxz (ix_inj hx (mem_of_last hz) h)
  have e4 := ix_lt hx
  rw [hyz, e2, e1] at h2
  omega
theorem three_core [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (f : V) (hall : ∀ m, ∃ y ∈ R m, G.Adj f y)
    (hA : ∀ i j, i ≠ j → G.Adj f (a i) → G.Adj f (a j) → False)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ [f]})) :
    ∃ l, Out4At G (revP R) b l [f] := by
  classical
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have hab : ∀ m, a m ≠ b m := fun m => head_ne_last (hR.1 m).1 (hR.1 m).2 (ha m) (hb m)
  have key : ∀ i j, i ≠ j → (∃ y ∈ R i, y ≠ b i ∧ G.Adj f y) →
      (∃ y ∈ R j, y ≠ b j ∧ G.Adj f y) → False := by
    intro i j hij ⟨yi, hyi, hyib, hfyi⟩ ⟨yj, hyj, hyjb, hfyj⟩
    obtain ⟨k, hki, hkj⟩ := third i j hij
    let S0 := Finset.univ.filter (fun x => x ∈ R i ∧ x ≠ b i)
    let S1 := Finset.univ.filter (fun x => x ∈ R j ∧ x ≠ b j)
    let S2 := Finset.univ.filter (fun x => x ∈ R k)
    have m0 : ∀ x, x ∈ S0 ↔ x ∈ R i ∧ x ≠ b i := fun x => by simp [S0]
    have m1 : ∀ x, x ∈ S1 ↔ x ∈ R j ∧ x ≠ b j := fun x => by simp [S1]
    have m2 : ∀ x, x ∈ S2 ↔ x ∈ R k := fun x => by simp [S2]
    have res := link_sets G hG f S0 S1 S2 (a i) (a j) (a k) ((m0 _).mpr ⟨haR i, hab i⟩)
      ((m1 _).mpr ⟨haR j, hab j⟩) ((m2 _).mpr (haR k))
      (fun x hx hx' => dis i j hij x ((m0 x).mp hx).1 ((m1 x).mp hx').1)
      (fun x hx hx' => dis i k (Ne.symm hki) x ((m0 x).mp hx).1 ((m2 x).mp hx'))
      (fun x hx hx' => dis j k (Ne.symm hkj) x ((m1 x).mp hx).1 ((m2 x).mp hx'))
      (by
        intro x hx y hy
        rw [m0] at hx; rw [m1] at hy
        rw [pr_adj hR ha hb hij hx.1 hy.1]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd h hx.2
        · exact Or.inl)
      (by
        intro x hx y hy
        rw [m0] at hx; rw [m2] at hy
        rw [pr_adj hR ha hb (Ne.symm hki) hx.1 hy]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd h hx.2
        · exact Or.inl)
      (by
        intro x hx y hy
        rw [m1] at hx; rw [m2] at hy
        rw [pr_adj hR ha hb (Ne.symm hkj) hx.1 hy]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd h hx.2
        · exact Or.inl)
      ⟨yi, (m0 _).mpr ⟨hyi, hyib⟩, hfyi, reach_pre (hR.1 i).1 (ha i) (hb i) hyi hyib
        (fun y hy hyb => (m0 y).mpr ⟨hy, hyb⟩)⟩
      ⟨yj, (m1 _).mpr ⟨hyj, hyjb⟩, hfyj, reach_pre (hR.1 j).1 (ha j) (hb j) hyj hyjb
        (fun y hy hyb => (m1 y).mpr ⟨hy, hyb⟩)⟩
      (by
        obtain ⟨yk, hyk, hfyk⟩ := hall k
        exact ⟨yk, (m2 _).mpr hyk, hfyk, reach_chain (fun x hx => (m2 x).mpr hx)
          (ip_chain (hR.1 k).1) _ (haR k) _ hyk⟩)
    rcases res with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hA i j hij h h'
    · exact hA i k (Ne.symm hki) h h'
    · exact hA j k (Ne.symm hkj) h h'
  obtain ⟨l, hl⟩ : ∃ l, ∀ m, m ≠ l → ¬ ∃ y ∈ R m, y ≠ b m ∧ G.Adj f y := by
    by_cases h : ∃ l, ∃ y ∈ R l, y ≠ b l ∧ G.Adj f y
    · obtain ⟨l, hl⟩ := h
      exact ⟨l, fun m hml hm => key m l hml hm hl⟩
    · exact ⟨0, fun m _ hm => h ⟨m, hm⟩⟩
  have hfb : ∀ m, m ≠ l → ∀ y ∈ R m, G.Adj f y → y = b m := by
    intro m hml y hy hfy
    by_contra hne
    exact hl m hml ⟨y, hy, hne, hfy⟩
  obtain ⟨i, j, hij, hil, hjl⟩ := fin3ex l
  have fbi : G.Adj f (b i) := by
    obtain ⟨y, hy, hfy⟩ := hall i
    rw [← hfb i hil y hy hfy]; exact hfy
  have fbj : G.Adj f (b j) := by
    obtain ⟨y, hy, hfy⟩ := hall j
    rw [← hfb j hjl y hy hfy]; exact hfy
  obtain ⟨k, hk, hkb, hfk⟩ : ∃ k ∈ R l, k ≠ b l ∧ G.Adj f k := by
    by_contra H
    apply hloc
    refine Or.inr (Or.inr ?_)
    rintro x ⟨⟨m, hxm⟩, v, hv, hvx⟩
    have hv' : v = f := by simpa using hv
    subst hv'
    by_cases hml : m = l
    · subst hml
      by_contra hxb
      exact H ⟨x, hxm, fun h => hxb ⟨m, h.symm⟩, hvx⟩
    · exact ⟨m, (hfb m hml x hxm hvx).symm⟩
  refine ⟨l, i, j, hij, hil, hjl, ?_, ⟨f, k, rfl, rev_mem.mpr hk, hkb, hfk⟩, ?_⟩
  · intro v hv
    simp only [List.head?_cons, Option.some.injEq] at hv
    subst hv
    exact ⟨fbi, fbj⟩
  · intro v hv k' hk' hk'b hvk'
    have hv' : v = f := by simpa using hv
    subst hv'
    rw [pverts_rev] at hk'
    obtain ⟨m, hm⟩ := hk'
    by_cases hml : m = l
    · subst hml
      exact Or.inr ⟨rfl, rev_mem.mpr hm⟩
    · have := hfb m hml k' hm hvk'
      subst this
      rcases fin3 i j l m hij hil hjl hml with h | h
      · subst h; exact Or.inl ⟨rfl, Or.inl rfl⟩
      · subst h; exact Or.inl ⟨rfl, Or.inr rfl⟩
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem claim2_core [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (p : Fin 3) (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn) (hfn : f1 ≠ fn)
    (hX1 : ∀ v ∈ P, v ≠ f1 → ∀ k ∈ pverts R, G.Adj v k → k ∈ Set.range a)
    (hX2 : ∀ v ∈ P, v ≠ fn → ∀ k ∈ pverts R, G.Adj v k → k ∈ R p)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P})) :
    Out4At G R a p P.reverse := by
  classical
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hab : ∀ m, a m ≠ b m := fun m => head_ne_last (hR.1 m).1 (hR.1 m).2 (ha m) (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have ip0 : ∀ m, (R m).idxOf (a m) = 0 := fun m => ix_head (ha m)
  have ipl : ∀ m, (R m).idxOf (b m) = (R m).length - 1 := fun m => ix_last (hR.1 m).1.2.1 (hb m)
  have f1P : f1 ∈ P := mem_of_head h1
  have fnP : fn ∈ P := mem_of_last hn
  obtain ⟨x, hx, hxa, hfx⟩ : ∃ x ∈ R p, x ≠ a p ∧ G.Adj f1 x := by
    by_contra H
    apply hloc
    refine Or.inr (Or.inl ?_)
    rintro y ⟨hyK, v, hv, hvy⟩
    by_cases hv1 : v = f1
    · subst hv1
      have hyp := hX2 v hv hfn y hyK hvy
      by_contra hya
      exact H ⟨y, hyp, fun h => hya ⟨p, h.symm⟩, hvy⟩
    · exact hX1 v hv hv1 y hyK hvy
  obtain ⟨m, hmp, hfnm⟩ : ∃ m, m ≠ p ∧ G.Adj fn (a m) := by
    by_contra H
    apply hloc
    refine Or.inl ⟨p, ?_⟩
    rintro y ⟨hyK, v, hv, hvy⟩
    by_cases hvn : v = fn
    · subst hvn
      obtain ⟨t, rfl⟩ := hX1 v hv (Ne.symm hfn) y hyK hvy
      by_cases htp : t = p
      · subst htp; exact haR t
      · exact absurd ⟨t, htp, hvy⟩ H
    · exact hX2 v hv hvn y hyK hvy
  obtain ⟨m', hm'p, hm'm⟩ := third p m (Ne.symm hmp)
  have hfr : P.reverse.head? = some fn := by rw [List.head?_reverse]; exact hn
  have hlr : P.reverse.getLast? = some f1 := by rw [List.getLast?_reverse]; exact h1
  by_cases hm' : G.Adj fn (a m')
  · refine ⟨m, m', Ne.symm hm'm, hmp, hm'p, ?_, ⟨f1, x, hlr, hx, hxa, hfx⟩, ?_⟩
    · intro v hv
      rw [hfr] at hv
      cases Option.some_inj.mp hv
      exact ⟨hfnm, hm'⟩
    · intro v hv k hk hka hvk
      have hv' := List.mem_reverse.mp hv
      by_cases hvn : v = fn
      · subst hvn
        obtain ⟨t, rfl⟩ := hX1 v hv' (Ne.symm hfn) k hk hvk
        have htp : t ≠ p := fun h => hka (h ▸ rfl)
        rcases fin3 m m' p t (Ne.symm hm'm) hmp hm'p htp with h | h
        · exact Or.inl ⟨hfr, Or.inl (h ▸ rfl)⟩
        · exact Or.inl ⟨hfr, Or.inr (h ▸ rfl)⟩
      · by_cases hv1 : v = f1
        · subst hv1
          exact Or.inr ⟨hlr, hX2 v hv' hvn k hk hvk⟩
        · exfalso
          obtain ⟨t, rfl⟩ := hX1 v hv' hv1 k hk hvk
          have := idx_a hR ha (hX2 v hv' hvn _ hk hvk)
          exact hka (this ▸ rfl)
  · exfalso
    let S0 := Finset.univ.filter (fun y => (y ∈ R p ∧ y ≠ a p) ∨ y ∈ P)
    let S1 := Finset.univ.filter (fun y => y ∈ R m ∧ y ≠ a m)
    let S2 := Finset.univ.filter (fun y => y ∈ R m')
    have m0 : ∀ y, y ∈ S0 ↔ (y ∈ R p ∧ y ≠ a p) ∨ y ∈ P := fun y => by simp [S0]
    have m1 : ∀ y, y ∈ S1 ↔ y ∈ R m ∧ y ≠ a m := fun y => by simp [S1]
    have m2 : ∀ y, y ∈ S2 ↔ y ∈ R m' := fun y => by simp [S2]
    have res := link_sets G hG (a m) S0 S1 S2 (b p) (b m) (b m')
      ((m0 _).mpr (Or.inl ⟨hbR p, (hab p).symm⟩)) ((m1 _).mpr ⟨hbR m, (hab m).symm⟩)
      ((m2 _).mpr (hbR m'))
      (by
        intro y hy hy'
        rw [m0] at hy; rw [m1] at hy'
        rcases hy with ⟨h, -⟩ | h
        · exact dis p m (Ne.symm hmp) y h hy'.1
        · exact hPK y h (hpv m y hy'.1))
      (by
        intro y hy hy'
        rw [m0] at hy; rw [m2] at hy'
        rcases hy with ⟨h, -⟩ | h
        · exact dis p m' (Ne.symm hm'p) y h hy'
        · exact hPK y h (hpv m' y hy'))
      (fun y hy hy' => dis m m' (Ne.symm hm'm) y ((m1 y).mp hy).1 ((m2 y).mp hy'))
      (by
        intro y hy z hz
        rw [m0] at hy; rw [m1] at hz
        rcases hy with ⟨hyp, hya⟩ | hyP
        · rw [pr_adj hR ha hb (Ne.symm hmp) hyp hz.1]
          constructor
          · rintro (⟨h, -⟩ | h)
            · exact absurd h hya
            · exact h
          · exact Or.inr
        · constructor
          · intro hyz
            exfalso
            by_cases hy1 : y = f1
            · subst hy1
              exact dis m p hmp z hz.1 (hX2 y hyP hfn z (hpv m z hz.1) hyz)
            · obtain ⟨t, ht⟩ := hX1 y hyP hy1 z (hpv m z hz.1) hyz
              subst ht
              exact hz.2 (idx_a hR ha hz.1 ▸ rfl)
          · rintro ⟨rfl, -⟩; exact absurd (hpv p _ (hbR p)) (hPK _ hyP))
      (by
        intro y hy z hz
        rw [m0] at hy; rw [m2] at hz
        rcases hy with ⟨hyp, hya⟩ | hyP
        · rw [pr_adj hR ha hb (Ne.symm hm'p) hyp hz]
          constructor
          · rintro (⟨h, -⟩ | h)
            · exact absurd h hya
            · exact h
          · exact Or.inr
        · constructor
          · intro hyz
            exfalso
            by_cases hyn : y = fn
            · subst hyn
              obtain ⟨t, ht⟩ := hX1 y hyP (Ne.symm hfn) z (hpv m' z hz) hyz
              subst ht
              have := idx_a hR ha hz
              subst this
              exact hm' hyz
            · exact dis m' p hm'p z hz (hX2 y hyP hyn z (hpv m' z hz) hyz)
          · rintro ⟨rfl, -⟩; exact absurd (hpv p _ (hbR p)) (hPK _ hyP))
      (by
        intro y hy z hz
        rw [m1] at hy; rw [m2] at hz
        rw [pr_adj hR ha hb hm'm.symm hy.1 hz]
        constructor
        · rintro (⟨h, -⟩ | h)
          · exact absurd h hy.2
          · exact h
        · exact Or.inr)
      (by
        refine ⟨fn, (m0 _).mpr (Or.inr fnP), hfnm.symm, ?_⟩
        have r1 : (SPGT.RR.Hgraph G S0).Reachable (b p) x := by
          refine reach_ix (hR.1 p).1 (hbR p) hx ?_
          intro z hz h1' h2'
          rw [m0]
          refine Or.inl ⟨hz, fun hza => ?_⟩
          have e3 : (R p).idxOf x ≠ 0 := fun h => hxa (ix_inj hx (haR p) (h.trans (ip0 p).symm))
          rw [hza, ip0, ipl] at h1'
          have := ix_lt hx
          omega
        exact (r1.trans (hadj_reach hfx.symm ((m0 _).mpr (Or.inl ⟨hx, hxa⟩))
          ((m0 _).mpr (Or.inr f1P)))).trans
          (reach_chain (fun y hy => (m0 y).mpr (Or.inr hy)) (ip_chain hP) _ f1P _ fnP))
      (by
        have hl2 := (hR.1 m).2
        have e0 : (R m)[0]'(by omega) = a m := by
          have := ha m
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some_inj.mp this
        have hne : (R m)[1]'(by omega) ≠ a m := by
          rw [← e0]; intro h
          have := (hR.1 m).1.2.1.getElem_inj_iff.mp h
          omega
        refine ⟨(R m)[1]'(by omega), (m1 _).mpr ⟨List.getElem_mem _, hne⟩, ?_, ?_⟩
        · have := ip_chain (hR.1 m).1 0 (by omega)
          rwa [e0] at this
        · have := reach_pre (T := S1) (ip_reverse (hR.1 m).1) (rev_head hb m) (rev_last ha m)
            (List.mem_reverse.mpr (List.getElem_mem _)) hne
            (fun y hy hya => (m1 y).mpr ⟨List.mem_reverse.mp hy, hya⟩)
          exact this)
      ⟨a m', (m2 _).mpr (haR m'), by
        rw [pr_adj hR ha hb (Ne.symm hm'm) (haR m) (haR m')]; exact Or.inl ⟨rfl, rfl⟩,
        reach_chain (fun y hy => (m2 y).mpr hy) (ip_chain (hR.1 m').1) _ (hbR m') _ (haR m')⟩
    have n1 : ¬ G.Adj (a m) (b p) := by
      rw [pr_adj hR ha hb hmp (haR m) (hbR p)]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hab p h.symm
      · exact hab m h
    have n2 : ¬ G.Adj (a m) (b m') := by
      rw [pr_adj hR ha hb hm'm.symm (haR m) (hbR m')]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hab m' h.symm
      · exact hab m h
    rcases res with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact n1 h
    · exact n1 h
    · exact n2 h
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem ev_iff (x y n : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (h : Even (x - 1) ↔ Even (y - 1)) :
    Even (x + n) ↔ Even (y + n) := by
  simp only [Nat.even_iff] at h ⊢
  by_cases h1 : (x - 1) % 2 = 0
  · have h2 := h.mp h1
    constructor <;> intro <;> omega
  · have h2 : ¬ (y - 1) % 2 = 0 := fun h' => h1 (h.mpr h')
    constructor <;> intro <;> omega
theorem claim3_core [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (P : List V) (hP : IsInducedPath G P)
    (hPK : ∀ v ∈ P, v ∉ pverts R) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn) (hfn : f1 ≠ fn)
    (hX1 : ∀ v ∈ P, v ≠ f1 → ∀ k ∈ pverts R, G.Adj v k → k ∈ Set.range a)
    (hX2 : ∀ v ∈ P, v ≠ fn → ∀ k ∈ pverts R, G.Adj v k → k ∈ Set.range b)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P})) :
    ∃ f, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ P) ∧
      (Out1 G R f ∨ Out2 G R a b f ∨ Out3 G R a b f ∨ Out4 G R a b f) := by
  classical
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have f1P : f1 ∈ P := mem_of_head h1
  have fnP : fn ∈ P := mem_of_last hn
  have hl2 : 2 ≤ P.length := by
    by_contra h
    have : P.length = 1 := by have := List.length_pos_iff.mpr hP.1; omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp this
    simp at h1 hn
    exact hfn (h1.symm.trans hn)
  have bna : ∀ s t, b s ≠ a t := b_ne_a hR ha hb
  have hcl : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k →
      (v = fn ∧ k ∈ Set.range a) ∨ (v = f1 ∧ k ∈ Set.range b) := by
    intro v hv k hk hvk
    by_cases hv1 : v = f1
    · subst hv1; exact Or.inr ⟨rfl, hX2 v hv hfn k hk hvk⟩
    · by_cases hvn : v = fn
      · exact Or.inl ⟨hvn, hX1 v hv hv1 k hk hvk⟩
      · exfalso
        obtain ⟨t, rfl⟩ := hX1 v hv hv1 k hk hvk
        obtain ⟨t', h⟩ := hX2 v hv hvn _ hk hvk
        exact bna t' t h
  have cross : ∀ m, ∀ x ∈ R m, ∀ y ∈ P, G.Adj x y →
      (y = fn ∧ x = a m) ∨ (y = f1 ∧ x = b m) := by
    intro m x hx y hy hxy
    rcases hcl y hy x (hpv m x hx) hxy.symm with ⟨h, t, rfl⟩ | ⟨h, t, rfl⟩
    · exact Or.inl ⟨h, by rw [idx_a hR ha hx]⟩
    · exact Or.inr ⟨h, by rw [idx_b hR hb hx]⟩
  have hdisj : ∀ x ∈ pverts R, x ∉ P := fun x hx hxP => hPK x hxP hx
  have hlenR : ∀ m, 2 ≤ (R m).length := fun m => (hR.1 m).2
  have H1 : ∀ m, G.Adj fn (a m) → G.Adj f1 (b m) → Even ((R m).length + P.length) := by
    intro m hfa hfb
    refine hole2 hG (hR.1 m).1 hP (ha m) (hb m) h1 hn
      (fun x hx => hdisj x (hpv m x hx)) ?_ (by have := hlenR m; omega)
    intro x hx y hy
    constructor
    · intro hxy
      rcases cross m x hx y hy hxy with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inr ⟨h', h⟩
      · exact Or.inl ⟨h', h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hfb.symm
      · exact hfa.symm
  have H2 : ∀ p q, p ≠ q → G.Adj fn (a p) → G.Adj f1 (b q) → ¬ G.Adj fn (a q) →
      Even ((R q).length + 1 + P.length) := by
    intro p q hpq hfa hfb hnot
    have hapq : a p ∉ R q := dis p q hpq _ (haR p)
    have hL : IsInducedPath G (a p :: R q) := by
      refine ip_cons (hR.1 q).1 hapq ?_
      intro x hx
      rw [pr_adj hR ha hb hpq (haR p) hx, ha q]
      constructor
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · rfl
        · exact absurd h.symm (bna p p)
      · intro h; exact Or.inl ⟨rfl, (Option.some_inj.mp h).symm⟩
    have hlast : (a p :: R q).getLast? = some (b q) := by simp [List.getLast?_cons, hb q]
    have := hole2 hG hL hP rfl hlast h1 hn (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hdisj _ (hpv p _ (haR p))
        · exact hdisj x (hpv q x hx)) (by
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx
        · constructor
          · intro hxy
            rcases hcl y hy _ (hpv p _ (haR p)) hxy.symm with ⟨h, -⟩ | ⟨-, t, ht⟩
            · exact Or.inr ⟨rfl, h⟩
            · exact absurd ht (bna t p)
          · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
            · exact absurd h.symm (bna q p)
            · exact hfa.symm
        · constructor
          · intro hxy
            rcases cross q x hx y hy hxy with ⟨rfl, rfl⟩ | ⟨h, h'⟩
            · exact absurd hxy.symm hnot
            · exact Or.inl ⟨h', h⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, -⟩)
            · exact hfb.symm
            · exact absurd hx hapq) (by have := hlenR q; simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this
  have H2' : ∀ p q, p ≠ q → G.Adj fn (a p) → G.Adj f1 (b q) → ¬ G.Adj f1 (b p) →
      Even ((R p).length + 1 + P.length) := by
    intro p q hpq hfa hfb hnot
    have hbqp : b q ∉ R p := dis q p (Ne.symm hpq) _ (hbR q)
    have hL : IsInducedPath G (R p ++ [b q]) := by
      refine ip_append_single (hR.1 p).1 hbqp ?_
      intro x hx
      rw [pr_adj hR ha hb hpq hx (hbR q), hb p]
      constructor
      · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
        · exact absurd h (bna q q)
        · rfl
      · intro h; exact Or.inr ⟨(Option.some_inj.mp h).symm, rfl⟩
    have hhead : (R p ++ [b q]).head? = some (a p) := by rw [List.head?_append, ha p]; rfl
    have hlast : (R p ++ [b q]).getLast? = some (b q) := by simp
    have := hole2 hG hL hP hhead hlast h1 hn (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hdisj x (hpv p x hx)
        · rw [List.mem_singleton.mp hx]; exact hdisj _ (hpv q _ (hbR q))) (by
        intro x hx y hy
        rcases List.mem_append.mp hx with hx | hx
        · constructor
          · intro hxy
            rcases cross p x hx y hy hxy with ⟨h, h'⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨h', h⟩
            · exact absurd hxy.symm hnot
          · rintro (⟨rfl, -⟩ | ⟨rfl, rfl⟩)
            · exact absurd hx hbqp
            · exact hfa.symm
        · rw [List.mem_singleton.mp hx]
          constructor
          · intro hxy
            rcases hcl y hy _ (hpv q _ (hbR q)) hxy.symm with ⟨-, t, ht⟩ | ⟨h, -⟩
            · exact absurd ht.symm (bna q t)
            · exact Or.inl ⟨rfl, h⟩
          · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
            · exact hfb.symm
            · exact absurd h (bna q p)) (by have := hlenR p; simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this
  have H3 : ∀ p q r, p ≠ q → r ≠ p → r ≠ q → G.Adj fn (a p) → G.Adj f1 (b q) →
      ¬ G.Adj fn (a r) → ¬ G.Adj f1 (b r) → Even ((R r).length + 2 + P.length) := by
    intro p q r hpq hrp hrq hfa hfb n1 n2
    have hbqr : b q ∉ R r := dis q r (Ne.symm hrq) _ (hbR q)
    have hL0 : IsInducedPath G (R r ++ [b q]) := by
      refine ip_append_single (hR.1 r).1 hbqr ?_
      intro x hx
      rw [pr_adj hR ha hb hrq hx (hbR q), hb r]
      constructor
      · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
        · exact absurd h (bna q q)
        · rfl
      · intro h; exact Or.inr ⟨(Option.some_inj.mp h).symm, rfl⟩
    have hhead0 : (R r ++ [b q]).head? = some (a r) := by rw [List.head?_append, ha r]; rfl
    have hap : a p ∉ R r ++ [b q] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨dis p r (Ne.symm hrp) _ (haR p), (bna q p).symm⟩
    have hL : IsInducedPath G (a p :: (R r ++ [b q])) := by
      refine ip_cons hL0 hap ?_
      intro x hx
      rw [hhead0]
      rcases List.mem_append.mp hx with hx | hx
      · rw [pr_adj hR ha hb (Ne.symm hrp) (haR p) hx]
        constructor
        · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
          · rfl
          · exact absurd h.symm (bna p p)
        · intro h; exact Or.inl ⟨rfl, (Option.some_inj.mp h).symm⟩
      · rw [List.mem_singleton.mp hx, pr_adj hR ha hb hpq (haR p) (hbR q)]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h (bna q q)
          · exact absurd h.symm (bna p p)
        · intro h; exact absurd (Option.some_inj.mp h) (bna q r).symm
    have hlast : (a p :: (R r ++ [b q])).getLast? = some (b q) := by simp [List.getLast?_cons]
    have := hole2 hG hL hP rfl hlast h1 hn (by
        intro x hx
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact hdisj _ (hpv p _ (haR p))
        · exact hdisj x (hpv r x hx)
        · exact hdisj _ (hpv q _ (hbR q))) (by
        intro x hx y hy
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · constructor
          · intro hxy
            rcases cross p _ (haR p) y hy hxy with ⟨h, -⟩ | ⟨-, h⟩
            · exact Or.inr ⟨rfl, h⟩
            · exact absurd h.symm (bna p p)
          · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
            · exact absurd h.symm (bna q p)
            · exact hfa.symm
        · constructor
          · intro hxy
            rcases cross r x hx y hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd hxy.symm n1
            · exact absurd hxy.symm n2
          · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
            · exact absurd hx hbqr
            · exact absurd hx (dis p r (Ne.symm hrp) _ (haR p))
        · constructor
          · intro hxy
            rcases cross q _ (hbR q) y hy hxy with ⟨-, h⟩ | ⟨h, -⟩
            · exact absurd h (bna q q)
            · exact Or.inl ⟨rfl, h⟩
          · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
            · exact hfb.symm
            · exact absurd h (bna q p)) (by have := hlenR r; simp; omega)
    simpa [Nat.add_assoc] using this
  have par : ∀ m m', Even ((R m).length + P.length) ↔ Even ((R m').length + P.length) :=
    fun m m' => ev_iff _ _ _ (by have := hlenR m; omega) (by have := hlenR m'; omega)
      (SPGT.Tools.prism_parity G hG R hR m m')
  obtain ⟨p, q, hpq, hfa, hfb⟩ : ∃ p q, p ≠ q ∧ G.Adj fn (a p) ∧ G.Adj f1 (b q) := by
    have exA : ∃ p, G.Adj fn (a p) := by
      by_contra H
      apply hloc
      refine Or.inr (Or.inr ?_)
      rintro x ⟨hxK, v, hv, hvx⟩
      rcases hcl v hv x hxK hvx with ⟨rfl, t, rfl⟩ | ⟨-, h⟩
      · exact absurd ⟨t, hvx⟩ H
      · exact h
    have exB : ∃ q, G.Adj f1 (b q) := by
      by_contra H
      apply hloc
      refine Or.inr (Or.inl ?_)
      rintro x ⟨hxK, v, hv, hvx⟩
      rcases hcl v hv x hxK hvx with ⟨-, h⟩ | ⟨rfl, t, rfl⟩
      · exact h
      · exact absurd ⟨t, hvx⟩ H
    obtain ⟨p0, hp0⟩ := exA
    obtain ⟨q0, hq0⟩ := exB
    by_cases h : p0 = q0
    · subst h
      by_contra H
      apply hloc
      refine Or.inl ⟨p0, ?_⟩
      rintro x ⟨hxK, v, hv, hvx⟩
      rcases hcl v hv x hxK hvx with ⟨rfl, t, rfl⟩ | ⟨rfl, t, rfl⟩
      · by_cases ht : t = p0
        · subst ht; exact haR t
        · exact absurd ⟨t, p0, ht, hvx, hq0⟩ H
      · by_cases ht : t = p0
        · subst ht; exact hbR t
        · exact absurd ⟨p0, t, Ne.symm ht, hp0, hvx⟩ H
    · exact ⟨p0, q0, h, hp0, hq0⟩
  obtain ⟨r, hrp, hrq⟩ := third p q hpq
  have hfr : P.reverse.head? = some fn := by rw [List.head?_reverse]; exact hn
  have hlr : P.reverse.getLast? = some f1 := by rw [List.getLast?_reverse]; exact h1
  have hall : ∀ t : Fin 3, t = p ∨ t = q ∨ t = r := fun t => fin3all p q r t hpq hrp hrq
  by_cases hE : Even ((R p).length + P.length)
  · 
    have hEm : ∀ m, Even ((R m).length + P.length) := fun m => (par p m).mp hE
    have nev : ∀ m, ¬ Even ((R m).length + 1 + P.length) := by
      intro m h
      have := hEm m
      rw [Nat.even_iff] at h this
      omega
    have aq : G.Adj fn (a q) := by
      by_contra h; exact nev q (H2 p q hpq hfa hfb h)
    have bp : G.Adj f1 (b p) := by
      by_contra h; exact nev p (H2' p q hpq hfa hfb h)
    by_cases hr : G.Adj fn (a r) ∨ G.Adj f1 (b r)
    · have both : G.Adj fn (a r) ∧ G.Adj f1 (b r) := by
        rcases hr with h | h
        · refine ⟨h, ?_⟩
          by_contra h'; exact nev r (H2' r p hrp h bp h')
        · refine ⟨?_, h⟩
          by_contra h'; exact nev r (H2 p r (Ne.symm hrp) hfa h h')
      refine ⟨P.reverse, ip_reverse hP, fun v hv => List.mem_reverse.mp hv,
        Or.inr (Or.inl ⟨by simpa using hl2, ?_⟩)⟩
      intro v hv k hk
      rw [hfr, hlr]
      constructor
      · intro hvk
        rcases hcl v (List.mem_reverse.mp hv) k hk hvk with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      · rintro (⟨h, t, rfl⟩ | ⟨h, t, rfl⟩)
        · cases Option.some_inj.mp h
          rcases hall t with rfl | rfl | rfl
          · exact hfa
          · exact aq
          · exact both.1
        · cases Option.some_inj.mp h
          rcases hall t with rfl | rfl | rfl
          · exact bp
          · exact hfb
          · exact both.2
    · have nar : ¬ G.Adj fn (a r) := fun h => hr (Or.inl h)
      have nbr : ¬ G.Adj f1 (b r) := fun h => hr (Or.inr h)
      refine ⟨P.reverse, ip_reverse hP, fun v hv => List.mem_reverse.mp hv,
        Or.inr (Or.inr (Or.inl ⟨by simpa using hl2, p, q, hpq, ?_⟩))⟩
      intro v hv k hk
      rw [hfr, hlr]
      constructor
      · intro hvk
        rcases hcl v (List.mem_reverse.mp hv) k hk hvk with ⟨rfl, t, rfl⟩ | ⟨rfl, t, rfl⟩
        · refine Or.inl ⟨rfl, ?_⟩
          rcases hall t with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hvk nar
        · refine Or.inr ⟨rfl, ?_⟩
          rcases hall t with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hvk nbr
      · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩) <;> cases Option.some_inj.mp h
        · exact hfa
        · exact aq
        · exact bp
        · exact hfb
  · 
    have hEm : ∀ m, ¬ Even ((R m).length + P.length) := fun m h => hE ((par p m).mpr h)
    have nq : ¬ G.Adj fn (a q) := fun h => hEm q (H1 q h hfb)
    have np : ¬ G.Adj f1 (b p) := fun h => hEm p (H1 p hfa h)
    have hr : G.Adj fn (a r) ∨ G.Adj f1 (b r) := by
      by_contra h
      have h3 := H3 p q r hpq hrp hrq hfa hfb (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
      apply hEm r
      rw [Nat.even_iff] at h3 ⊢
      omega
    rcases hr with h | h
    · have nb : ¬ G.Adj f1 (b r) := fun h' => hEm r (H1 r h h')
      refine ⟨P.reverse, ip_reverse hP, fun v hv => List.mem_reverse.mp hv,
        Or.inr (Or.inr (Or.inr ⟨q, Or.inl ⟨p, r, Ne.symm hrp, hpq, hrq, ?_,
          ⟨f1, b q, hlr, hbR q, bna q q, hfb⟩, ?_⟩⟩))⟩
      · intro v hv
        rw [hfr] at hv
        cases Option.some_inj.mp hv
        exact ⟨hfa, h⟩
      · intro v hv k hk hkq hvk
        rcases hcl v (List.mem_reverse.mp hv) k hk hvk with ⟨rfl, t, rfl⟩ | ⟨rfl, t, rfl⟩
        · refine Or.inl ⟨hfr, ?_⟩
          rcases hall t with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hkq
          · exact Or.inr rfl
        · refine Or.inr ⟨hlr, ?_⟩
          rcases hall t with rfl | rfl | rfl
          · exact absurd hvk np
          · exact hbR t
          · exact absurd hvk nb
    · have na : ¬ G.Adj fn (a r) := fun h' => hEm r (H1 r h' h)
      refine ⟨P, hP, fun v hv => hv,
        Or.inr (Or.inr (Or.inr ⟨p, Or.inr ⟨q, r, Ne.symm hrq, Ne.symm hpq, hrp, ?_,
          ⟨fn, a p, hn, rev_mem.mpr (haR p), (bna p p).symm, hfa⟩, ?_⟩⟩))⟩
      · intro v hv
        rw [h1] at hv
        cases Option.some_inj.mp hv
        exact ⟨hfb, h⟩
      · intro v hv k hk hkp hvk
        rw [pverts_rev] at hk
        rcases hcl v hv k hk hvk with ⟨rfl, t, rfl⟩ | ⟨rfl, t, rfl⟩
        · refine Or.inr ⟨hn, ?_⟩
          rcases hall t with rfl | rfl | rfl
          · exact rev_mem.mpr (haR t)
          · exact absurd hvk nq
          · exact absurd hvk na
        · refine Or.inl ⟨h1, ?_⟩
          rcases hall t with rfl | rfl | rfl
          · exact absurd rfl hkp
          · exact Or.inl rfl
          · exact Or.inr rfl
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem pair_exists {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V}
    (hR : IsPrism G R) (ha : ∀ i, (R i).head? = some (a i))
    (hb : ∀ i, (R i).getLast? = some (b i)) (X : Set V) (hXK : X ⊆ pverts R)
    (hX : ¬ IsLocal R a b X) :
    ∃ x1 ∈ X, ∃ x2 ∈ X, ¬ ((∃ m, x1 ∈ R m ∧ x2 ∈ R m) ∨
      (x1 ∈ Set.range a ∧ x2 ∈ Set.range a) ∨ (x1 ∈ Set.range b ∧ x2 ∈ Set.range b)) := by
  by_contra H
  have H' : ∀ x1 ∈ X, ∀ x2 ∈ X, ((∃ m, x1 ∈ R m ∧ x2 ∈ R m) ∨
      (x1 ∈ Set.range a ∧ x2 ∈ Set.range a) ∨ (x1 ∈ Set.range b ∧ x2 ∈ Set.range b)) :=
    fun x1 h1 x2 h2 => by by_contra h; exact H ⟨x1, h1, x2, h2, h⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have same : ∀ x m m', x ∈ R m → x ∈ R m' → m = m' := fun x m m' h h' => by
    by_contra hne; exact dis m m' hne x h h'
  have bna : ∀ s t, b s ≠ a t := b_ne_a hR ha hb
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ X, x ∉ Set.range b := by
    by_contra h
    exact hX (Or.inr (Or.inr fun x hx => by by_contra h'; exact h ⟨x, hx, h'⟩))
  obtain ⟨i, hxi⟩ := hXK hx
  obtain ⟨y, hy, hyi⟩ : ∃ y ∈ X, y ∉ R i := by
    by_contra h
    exact hX (Or.inl ⟨i, fun y hy => by by_contra h'; exact h ⟨y, hy, h'⟩⟩)
  obtain ⟨j, rfl⟩ : x ∈ Set.range a := by
    rcases H' _ hx y hy with ⟨m, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (same _ _ _ h1 hxi ▸ h2) hyi
    · exact h1
    · exact absurd h1 hxb
  have hji : j = i := idx_a hR ha hxi
  subst hji
  obtain ⟨k, rfl⟩ : y ∈ Set.range a := by
    rcases H' _ hx y hy with ⟨m, h1, h2⟩ | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd (same _ _ _ h1 hxi ▸ h2) hyi
    · exact h1
    · exact absurd h1 hxb
  have hkj : k ≠ j := by rintro rfl; exact hyi (mem_of_head (ha k))
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ X, z ∉ Set.range a := by
    by_contra h
    exact hX (Or.inr (Or.inl fun x hx => by by_contra h'; exact h ⟨x, hx, h'⟩))
  have hzj : z ∈ R j := by
    rcases H' _ hx z hz with ⟨m, h1, h2⟩ | ⟨-, h1⟩ | ⟨⟨t, ht⟩, -⟩
    · exact same _ _ _ h1 (mem_of_head (ha j)) ▸ h2
    · exact absurd h1 hza
    · exact absurd ht (bna t j)
  rcases H' _ hy z hz with ⟨m, h1, h2⟩ | ⟨-, h1⟩ | ⟨⟨t, ht⟩, -⟩
  · have := same _ _ _ h1 (mem_of_head (ha k))
    subst this
    exact dis m j hkj z h2 hzj
  · exact hza h1
  · exact bna t k ht
theorem loc_pred {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} {P : List V} {w : V}
    (h : IsLocal R a b (attach G (pverts R) {v | v ∈ P ∧ v ≠ w})) :
    (∃ m, ∀ v ∈ P, v ≠ w → ∀ k ∈ pverts R, G.Adj v k → k ∈ R m) ∨
    (∀ v ∈ P, v ≠ w → ∀ k ∈ pverts R, G.Adj v k → k ∈ Set.range a) ∨
    (∀ v ∈ P, v ≠ w → ∀ k ∈ pverts R, G.Adj v k → k ∈ Set.range b) := by
  rcases h with ⟨m, hm⟩ | hA | hB
  · exact Or.inl ⟨m, fun v hv hvw k hk hvk => hm ⟨hk, v, ⟨hv, hvw⟩, hvk⟩⟩
  · exact Or.inr (Or.inl fun v hv hvw k hk hvk => hA ⟨hk, v, ⟨hv, hvw⟩, hvk⟩)
  · exact Or.inr (Or.inr fun v hv hvw k hk hvk => hB ⟨hk, v, ⟨hv, hvw⟩, hvk⟩)
theorem both_sub {G : SimpleGraph V} {R : Fin 3 → List V} {P : List V} {f1 fn : V}
    (hfn : f1 ≠ fn) (S : Set V)
    (h1 : ∀ v ∈ P, v ≠ f1 → ∀ k ∈ pverts R, G.Adj v k → k ∈ S)
    (h2 : ∀ v ∈ P, v ≠ fn → ∀ k ∈ pverts R, G.Adj v k → k ∈ S) :
    attach G (pverts R) {v | v ∈ P} ⊆ S := by
  rintro x ⟨hxK, v, hv, hvx⟩
  by_cases hv1 : v = f1
  · subst hv1; exact h2 v hv hfn x hxK hvx
  · exact h1 v hv hv1 x hxK hvx
theorem core101 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (P : List V) (hP : IsInducedPath G P) (hPK : ∀ v ∈ P, v ∉ pverts R)
    (hmaj : ∀ v ∈ P, ¬ IsMajor G a b v) (f1 fn : V) (h1 : P.head? = some f1)
    (hn : P.getLast? = some fn) (x1 x2 : V) (hx1 : x1 ∈ pverts R) (hx2 : x2 ∈ pverts R)
    (hf1 : G.Adj f1 x1) (hfn2 : G.Adj fn x2)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P}))
    (hmin1 : f1 ≠ fn → IsLocal R a b (attach G (pverts R) {v | v ∈ P ∧ v ≠ f1}))
    (hmin2 : f1 ≠ fn → IsLocal R a b (attach G (pverts R) {v | v ∈ P ∧ v ≠ fn})) :
    ∃ f, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ P) ∧
      (Out1 G R f ∨ Out2 G R a b f ∨ Out3 G R a b f ∨ Out4 G R a b f) := by
  classical
  have haR : ∀ m, a m ∈ R m := fun m => mem_of_head (ha m)
  have hbR : ∀ m, b m ∈ R m := fun m => mem_of_last (hb m)
  have hpv : ∀ m, ∀ x ∈ R m, x ∈ pverts R := fun m x hx => ⟨m, hx⟩
  have dis : ∀ m m', m ≠ m' → ∀ x ∈ R m, x ∉ R m' := fun m m' h x hx => hR.2.1 m m' h x hx
  have f1P : f1 ∈ P := mem_of_head h1
  have fnP : fn ∈ P := mem_of_last hn
  have hlocr : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P.reverse}) := by
    simpa only [List.mem_reverse] using hloc
  have hPKr : ∀ v ∈ P.reverse, v ∉ pverts R := fun v hv => hPK v (List.mem_reverse.mp hv)
  have h1r : P.reverse.head? = some fn := by rw [List.head?_reverse]; exact hn
  have hnr : P.reverse.getLast? = some f1 := by rw [List.getLast?_reverse]; exact h1
  by_cases hfn : f1 = fn
  · 
    subst hfn
    have hPs : P = [f1] := by
      have hlen : P.length = 1 := by
        by_contra h
        have : 2 ≤ P.length := by have := List.length_pos_iff.mpr hP.1; omega
        exact head_ne_last hP this h1 hn rfl
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp at h1; rw [h1]
    subst hPs
    by_cases hall : ∀ m, ∃ y ∈ R m, G.Adj f1 y
    · have hM := hmaj f1 (by simp)
      by_cases hA : ∃ i j, i ≠ j ∧ G.Adj f1 (a i) ∧ G.Adj f1 (a j)
      · have hB : ∀ i j, i ≠ j → G.Adj f1 (b i) → G.Adj f1 (b j) → False :=
          fun i j hij h1 h2 => hM ⟨hA, i, j, hij, h1, h2⟩
        obtain ⟨l, hl⟩ := three_core G hG (revP R) b a (prism_rev hR) (rev_head hb) (rev_last ha) f1
          (fun m => by obtain ⟨y, hy, h⟩ := hall m; exact ⟨y, rev_mem.mpr hy, h⟩) hB
          (by rw [pverts_rev, local_rev]; exact hloc)
        rw [revrev] at hl
        exact ⟨[f1], hP, fun v hv => hv, Or.inr (Or.inr (Or.inr ⟨l, Or.inl hl⟩))⟩
      · have hA' : ∀ i j, i ≠ j → G.Adj f1 (a i) → G.Adj f1 (a j) → False :=
          fun i j hij h1 h2 => hA ⟨i, j, hij, h1, h2⟩
        obtain ⟨l, hl⟩ := three_core G hG R a b hR ha hb f1 hall hA' hloc
        exact ⟨[f1], hP, fun v hv => hv, Or.inr (Or.inr (Or.inr ⟨l, Or.inr hl⟩))⟩
    · obtain ⟨r, hr⟩ : ∃ r, ∀ y ∈ R r, ¬ G.Adj f1 y := by
        by_contra h
        exact hall fun m => by
          by_contra h'
          exact h ⟨m, fun y hy hfy => h' ⟨y, hy, hfy⟩⟩
      obtain ⟨p, q, hpq, hpr, hqr⟩ := fin3ex r
      have hcls : ∀ k ∈ pverts R, G.Adj f1 k → k ∈ R p ∨ k ∈ R q := by
        rintro k ⟨m, hm⟩ hk
        by_cases hmr : m = r
        · subst hmr; exact absurd hk (hr k hm)
        · rcases fin3 p q r m hpq hpr hqr hmr with rfl | rfl
          · exact Or.inl hm
          · exact Or.inr hm
      have hE : ∀ v ∈ [f1], ∀ k ∈ pverts R, G.Adj v k →
          (v = f1 ∧ k ∈ R p) ∨ (v = f1 ∧ k ∈ R q) := by
        intro v hv k hk hvk
        have hv' : v = f1 := by simpa using hv
        subst hv'
        rcases hcls k hk hvk with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      have hp1 : ∃ k ∈ R p, G.Adj f1 k := by
        by_contra H
        apply hloc
        refine Or.inl ⟨q, ?_⟩
        rintro x ⟨hxK, v, hv, hvx⟩
        have hv' : v = f1 := by simpa using hv
        subst hv'
        rcases hcls x hxK hvx with h | h
        · exact absurd ⟨x, h, hvx⟩ H
        · exact h
      have hq1 : ∃ k ∈ R q, G.Adj f1 k := by
        by_contra H
        apply hloc
        refine Or.inl ⟨p, ?_⟩
        rintro x ⟨hxK, v, hv, hvx⟩
        have hv' : v = f1 := by simpa using hv
        subst hv'
        rcases hcls x hxK hvx with h | h
        · exact h
        · exact absurd ⟨x, h, hvx⟩ H
      obtain ⟨t, s, ho⟩ := fin_case G hG R a b hR ha hb p q hpq [f1] hP hPK f1 f1 h1 hn hE hmaj
        hp1 hq1 hloc
      exact ⟨[f1], hP, fun v hv => hv, Or.inl ⟨p, q, t, s, ho⟩⟩
  · have L1 := loc_pred (hmin1 hfn)
    have L2 := loc_pred (hmin2 hfn)
    have hX1r : ∀ (S : Set V), (∀ v ∈ P, v ≠ f1 → ∀ k ∈ pverts R, G.Adj v k → k ∈ S) →
        ∀ v ∈ P.reverse, v ≠ f1 → ∀ k ∈ pverts R, G.Adj v k → k ∈ S :=
      fun S h v hv => h v (List.mem_reverse.mp hv)
    have hX2r : ∀ (S : Set V), (∀ v ∈ P, v ≠ fn → ∀ k ∈ pverts R, G.Adj v k → k ∈ S) →
        ∀ v ∈ P.reverse, v ≠ fn → ∀ k ∈ pverts R, G.Adj v k → k ∈ S :=
      fun S h v hv => h v (List.mem_reverse.mp hv)
    have tr : ∀ (S : Set V) (Q : List V) (w : V),
        (∀ v ∈ Q, v ≠ w → ∀ k ∈ pverts R, G.Adj v k → k ∈ S) →
        (∀ v ∈ Q, v ≠ w → ∀ k ∈ pverts (revP R), G.Adj v k → k ∈ S) :=
      fun S Q w h v hv hvw k hk => h v hv hvw k (by rw [pverts_rev] at hk; exact hk)
    have trm : ∀ (m : Fin 3) (Q : List V) (w : V),
        (∀ v ∈ Q, v ≠ w → ∀ k ∈ pverts R, G.Adj v k → k ∈ R m) →
        (∀ v ∈ Q, v ≠ w → ∀ k ∈ pverts (revP R), G.Adj v k → k ∈ revP R m) :=
      fun m Q w h v hv hvw k hk hvk => rev_mem.mpr (h v hv hvw k (by rw [pverts_rev] at hk; exact hk) hvk)
    have hPKrev : ∀ v ∈ P, v ∉ pverts (revP R) := by rw [pverts_rev]; exact hPK
    have hPKrr : ∀ v ∈ P.reverse, v ∉ pverts (revP R) := by rw [pverts_rev]; exact hPKr
    have hlocR : ¬ IsLocal (revP R) b a (attach G (pverts (revP R)) {v | v ∈ P}) := by
      rw [pverts_rev, local_rev]; exact hloc
    have hlocRr : ¬ IsLocal (revP R) b a (attach G (pverts (revP R)) {v | v ∈ P.reverse}) := by
      rw [pverts_rev, local_rev]; exact hlocr
    have hR' := prism_rev hR
    have ha' := rev_head hb
    have hb' := rev_last ha
    rcases L1 with ⟨m1, A1⟩ | A1 | A1 <;> rcases L2 with ⟨m2, A2⟩ | A2 | A2
    · 
      by_cases hm : m1 = m2
      · subst hm
        exact absurd (Or.inl ⟨m1, both_sub hfn _ A1 A2⟩) hloc
      · have hE : ∀ v ∈ P, ∀ k ∈ pverts R, G.Adj v k →
            (v = f1 ∧ k ∈ R m2) ∨ (v = fn ∧ k ∈ R m1) := by
          intro v hv k hk hvk
          by_cases hv1 : v = f1
          · exact Or.inl ⟨hv1, A2 v hv (hv1 ▸ hfn) k hk hvk⟩
          · by_cases hvn : v = fn
            · exact Or.inr ⟨hvn, A1 v hv hv1 k hk hvk⟩
            · exact absurd (A2 v hv hvn k hk hvk) (dis m1 m2 hm k (A1 v hv hv1 k hk hvk))
        obtain ⟨t, s, ho⟩ := fin_case G hG R a b hR ha hb m2 m1 (Ne.symm hm) P hP hPK f1 fn h1 hn
          hE hmaj ⟨x1, A2 f1 f1P hfn x1 hx1 hf1, hf1⟩
          ⟨x2, A1 fn fnP (Ne.symm hfn) x2 hx2 hfn2, hfn2⟩ hloc
        exact ⟨P, hP, fun v hv => hv, Or.inl ⟨m2, m1, t, s, ho⟩⟩
    · 
      have h := claim2_core G hG R a b hR ha hb m1 P.reverse (ip_reverse hP) hPKr fn f1 h1r hnr
        (Ne.symm hfn) (hX2r _ A2) (hX1r _ A1) hlocr
      rw [List.reverse_reverse] at h
      exact ⟨P, hP, fun v hv => hv, Or.inr (Or.inr (Or.inr ⟨m1, Or.inl h⟩))⟩
    · 
      have h := claim2_core G hG (revP R) b a hR' ha' hb' m1 P.reverse (ip_reverse hP) hPKrr fn f1
        h1r hnr (Ne.symm hfn) (tr _ _ _ (hX2r _ A2)) (trm _ _ _ (hX1r _ A1)) hlocRr
      rw [List.reverse_reverse] at h
      exact ⟨P, hP, fun v hv => hv, Or.inr (Or.inr (Or.inr ⟨m1, Or.inr h⟩))⟩
    · 
      have h := claim2_core G hG R a b hR ha hb m2 P hP hPK f1 fn h1 hn hfn A1 A2 hloc
      exact ⟨P.reverse, ip_reverse hP, fun v hv => List.mem_reverse.mp hv,
        Or.inr (Or.inr (Or.inr ⟨m2, Or.inl h⟩))⟩
    · exact absurd (Or.inr (Or.inl (both_sub hfn _ A1 A2))) hloc
    · 
      exact claim3_core G hG R a b hR ha hb P hP hPK f1 fn h1 hn hfn A1 A2 hloc
    · 
      have h := claim2_core G hG (revP R) b a hR' ha' hb' m2 P hP hPKrev f1 fn h1 hn hfn
        (tr _ _ _ A1) (trm _ _ _ A2) hlocR
      exact ⟨P.reverse, ip_reverse hP, fun v hv => List.mem_reverse.mp hv,
        Or.inr (Or.inr (Or.inr ⟨m2, Or.inr h⟩))⟩
    · 
      obtain ⟨f, hf, hfP, ho⟩ := claim3_core G hG R a b hR ha hb P.reverse (ip_reverse hP) hPKr
        fn f1 h1r hnr (Ne.symm hfn) (hX2r _ A2) (hX1r _ A1) hlocr
      exact ⟨f, hf, fun v hv => List.mem_reverse.mp (hfP v hv), ho⟩
    · exact absurd (Or.inr (Or.inr (both_sub hfn _ A1 A2))) hloc
end SPGT.S10A
open StrongPerfectGraph.Main SPGT SPGT.S10
namespace SPGT.S10A
variable {V : Type*}
theorem len2 {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) {x z : V}
    (h1 : P.head? = some x) (hn : P.getLast? = some z) (hxz : x ≠ z) : 2 ≤ P.length := by
  by_contra h
  have : P.length = 1 := by have := List.length_pos_iff.mpr hP.1; omega
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp this
  simp at h1 hn
  exact hxz (h1.symm.trans hn)
theorem lemma101 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) F)) (hmaj : ∀ v ∈ F, ¬ IsMajor G a b v) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out1 G R f ∨ Out2 G R a b f ∨ Out3 G R a b f ∨ Out4 G R a b f) := by
  classical
  have hex : ∃ n, ∃ F' : Set V, F' ⊆ F ∧ IsConnectedSet G F' ∧
      ¬ IsLocal R a b (attach G (pverts R) F') ∧ F'.ncard = n :=
    ⟨_, F, subset_rfl, hF, hloc, rfl⟩
  obtain ⟨F', hF'F, hF'c, hF'l, hF'n⟩ := Nat.find_spec hex
  have hmin : ∀ F'' ⊆ F', IsConnectedSet G F'' → F''.ncard < F'.ncard →
      IsLocal R a b (attach G (pverts R) F'') := by
    intro F'' hsub hc hlt
    by_contra hnl
    exact Nat.find_min hex (hF'n ▸ hlt) ⟨F'', hsub.trans hF'F, hc, hnl, rfl⟩
  obtain ⟨x1, hx1, x2, hx2, hpl⟩ := pair_exists hR ha hb _ (fun x hx => hx.1) hF'l
  obtain ⟨hx1K, w1, hw1, hw1x⟩ := hx1
  obtain ⟨hx2K, w2, hw2, hw2x⟩ := hx2
  have hr := hreach_of_conn (T := F'.toFinset) (by simp) hF'c hw1 hw2
  obtain ⟨P, hP, h1, hn, hPF⟩ := ipath_of_reach (by simpa using hw1) (by simpa using hw2) hr
  have hPF' : ∀ v ∈ P, v ∈ F' := fun v hv => by simpa using hPF v hv
  have hVP : {v | v ∈ P} ⊆ F' := fun v hv => hPF' v hv
  have hlocP : ¬ IsLocal R a b (attach G (pverts R) {v | v ∈ P}) := by
    intro hl
    apply hpl
    have m1 : x1 ∈ attach G (pverts R) {v | v ∈ P} := ⟨hx1K, w1, mem_of_head h1, hw1x⟩
    have m2 : x2 ∈ attach G (pverts R) {v | v ∈ P} := ⟨hx2K, w2, mem_of_last hn, hw2x⟩
    rcases hl with ⟨m, hm⟩ | hA | hB
    · exact Or.inl ⟨m, hm m1, hm m2⟩
    · exact Or.inr (Or.inl ⟨hA m1, hA m2⟩)
    · exact Or.inr (Or.inr ⟨hB m1, hB m2⟩)
  have hcard : {v | v ∈ P}.ncard = F'.ncard := by
    by_contra hne
    have hlt : {v | v ∈ P}.ncard < F'.ncard := lt_of_le_of_ne (Set.ncard_le_ncard hVP) hne
    exact hlocP (hmin _ hVP (conn_list hP) hlt)
  have sub : ∀ (Q : List V) (w : V), IsInducedPath G Q → (∀ v, v ∈ Q ↔ v ∈ P) →
      Q.head? = some w → (∀ z, Q.getLast? = some z → w ≠ z → 
      IsLocal R a b (attach G (pverts R) {v | v ∈ P ∧ v ≠ w})) := by
    intro Q w hQ hQP hw z hz hwz
    obtain ⟨t, -, ht, -, -, htmem⟩ := tail_facts hQ (len2 hQ hw hz hwz) hw hz
    have heq : {v | v ∈ P ∧ v ≠ w} = {v | v ∈ t} := by
      ext v
      simp only [Set.mem_setOf_eq, htmem, hQP]
    rw [heq]
    refine hmin _ (fun v hv => hPF' v ((hQP v).mp ((htmem v).mp hv).1)) (conn_list ht) ?_
    rw [← hcard, ← heq]
    refine Set.ncard_lt_ncard ⟨fun v hv => hv.1, fun h => ?_⟩
    have := h (show w ∈ {v | v ∈ P} from (hQP w).mp (mem_of_head hw))
    exact this.2 rfl
  have hmin1 : w1 ≠ w2 → IsLocal R a b (attach G (pverts R) {v | v ∈ P ∧ v ≠ w1}) :=
    fun hne => sub P w1 hP (fun v => Iff.rfl) h1 w2 hn hne
  have hmin2 : w1 ≠ w2 → IsLocal R a b (attach G (pverts R) {v | v ∈ P ∧ v ≠ w2}) :=
    fun hne => sub P.reverse w2 (ip_reverse hP) (fun v => List.mem_reverse)
      (by rw [List.head?_reverse]; exact hn) w1 (by rw [List.getLast?_reverse]; exact h1)
      (Ne.symm hne)
  obtain ⟨f, hf, hfP, ho⟩ := core101 G hG R a b hR ha hb P hP
    (fun v hv => hFK v (hF'F (hPF' v hv))) (fun v hv => hmaj v (hF'F (hPF' v hv))) w1 w2 h1 hn
    x1 x2 hx1K hx2K hw1x hw2x hlocP hmin1 hmin2
  exact ⟨f, hf, fun v hv => hF'F (hPF' v (hfP v hv)), ho⟩
end SPGT.S10A
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) F)) (hmaj : ∀ v ∈ F, ¬ IsMajor G a b v) :
    ∃ f : List V, IsInducedPath G f ∧ (∀ v ∈ f, v ∈ F) ∧
      (Out1 G R f ∨ Out2 G R a b f ∨ Out3 G R a b f ∨ Out4 G R a b f) :=
  SPGT.S10A.lemma101 G hG R a b hR ha hb F hFK hF hloc hmaj
