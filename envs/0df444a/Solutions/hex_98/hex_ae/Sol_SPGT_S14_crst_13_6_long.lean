-- Prove2me | solution 1 for SPGT.S14.crst_13_6_long
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:42.915137+00:00
-- url     : https://prove2.me/submissions/aab6685c-8f3f-4b1b-be42-eb25dff6969d

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Theorems.hex_4e.hex_83.Thm_StrongPerfectGraph_Wonderful_roussel_rubio
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
open StrongPerfectGraph.Main SPGT
namespace S14P
variable {V : Type*}
theorem ip_adj {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) {i j : ℕ}
    (hi : i < P.length) (hj : j < P.length) :
    G.Adj P[i] P[j] ↔ (i + 1 = j ∨ j + 1 = i) := by
  have := hP.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  simpa using this
theorem ip_inj {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) {i j : ℕ}
    (hi : i < P.length) (hj : j < P.length) (h : P[i] = P[j]) : i = j :=
  (List.Nodup.getElem_inj_iff hP.2.1).1 h
theorem seg_induced {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) (s len : ℕ)
    (h : s + len ≤ P.length) (hlen : 0 < len) :
    IsInducedPath G (List.ofFn fun k : Fin len => P[s + k]'(by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    simp at this; omega
  · rw [List.nodup_ofFn]
    intro x y hxy
    have := ip_inj hP (by omega) (by omega) hxy
    ext; omega
  · intro i j
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hi := i.2; have hj := j.2
    simp only [List.length_ofFn] at hi hj
    rw [ip_adj hP (by omega) (by omega)]
    omega
theorem mem_seg {P : List V} {s len : ℕ} {h : s + len ≤ P.length} {x : V} :
    x ∈ (List.ofFn fun k : Fin len => P[s + k]'(by omega)) ↔
      ∃ k, ∃ hk : k < len, x = P[s + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk s) h) := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, k.2, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
theorem mem_iff_idx {P : List V} {x : V} : x ∈ P ↔ ∃ i, ∃ hi : i < P.length, P[i] = x :=
  List.mem_iff_getElem
theorem seg_head {P : List V} {s len : ℕ} (h : s + len ≤ P.length) (hlen : 0 < len) :
    (List.ofFn fun k : Fin len => P[s + k]'(by omega)).head? = some (P[s]'(by omega)) := by
  rw [List.head?_eq_getElem?]
  simp [List.getElem?_ofFn, hlen]
theorem seg_last {P : List V} {s len : ℕ} (h : s + len ≤ P.length) (hlen : 0 < len) :
    (List.ofFn fun k : Fin len => P[s + k]'(by omega)).getLast? =
      some (P[s + len - 1]'(by omega)) := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  have : len - 1 < len := by omega
  simp only [this, dite_true, Option.some.injEq]
  congr 1; omega
theorem pair_induced {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : IsInducedPath G [x, y] := by
  refine ⟨by simp, by simp [h.ne], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm]
theorem isPrism_of {G : SimpleGraph V} {L0 L1 L2 : List V}
    (h0 : IsInducedPath G L0 ∧ 2 ≤ L0.length) (h1 : IsInducedPath G L1 ∧ 2 ≤ L1.length)
    (h2 : IsInducedPath G L2 ∧ 2 ≤ L2.length)
    (d01 : ∀ x ∈ L0, x ∉ L1) (d02 : ∀ x ∈ L0, x ∉ L2) (d12 : ∀ x ∈ L1, x ∉ L2)
    (c01 : ∀ x ∈ L0, ∀ y ∈ L1, (G.Adj x y ↔ (L0.head? = some x ∧ L1.head? = some y) ∨
      (L0.getLast? = some x ∧ L1.getLast? = some y)))
    (c02 : ∀ x ∈ L0, ∀ y ∈ L2, (G.Adj x y ↔ (L0.head? = some x ∧ L2.head? = some y) ∨
      (L0.getLast? = some x ∧ L2.getLast? = some y)))
    (c12 : ∀ x ∈ L1, ∀ y ∈ L2, (G.Adj x y ↔ (L1.head? = some x ∧ L2.head? = some y) ∨
      (L1.getLast? = some x ∧ L2.getLast? = some y))) :
    IsPrism G ![L0, L1, L2] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simpa
  · intro i j hij x hx
    fin_cases i <;> fin_cases j <;> simp at hij hx ⊢
    · exact d01 x hx
    · exact d02 x hx
    · exact fun h => d01 x h hx
    · exact d12 x hx
    · exact fun h => d02 x h hx
    · exact fun h => d12 x h hx
  · intro i j hij x hx y hy
    fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
    · exact c01 x hx y hy
    · exact c02 x hx y hy
    · rw [G.adj_comm]; exact (c01 y hy x hx).trans (by tauto)
    · exact c12 x hx y hy
    · rw [G.adj_comm]; exact (c02 y hy x hx).trans (by tauto)
    · rw [G.adj_comm]; exact (c12 y hy x hx).trans (by tauto)
end S14P
namespace S14P
variable {V : Type*}
theorem connected_of_set {G : SimpleGraph V} {X : Set V} (hX : IsConnectedSet G X)
    (hne : X.Nonempty) : (G.induce X).Connected := by
  obtain ⟨x, hx⟩ := hne
  haveI : Nonempty X := ⟨⟨x, hx⟩⟩
  refine ⟨fun u v => hX u.1 u.2 v.1 v.2⟩
theorem c5 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hodd : Odd (P.length - 1)) (hlong : 6 ≤ P.length) (hdisj : ∀ v ∈ P, v ∉ X)
    (hends : ∀ v, (P.head? = some v ∨ P.getLast? = some v) → IsCompleteTo G v X)
    (hedge : ∀ (i : ℕ) (u w : V), P[i]? = some u → P[i + 1]? = some w →
      ¬ (IsCompleteTo G u X ∧ IsCompleteTo G w X)) : False := by
  classical
  set n := P.length with hn
  have hh : P.head? = some (P[0]'(by omega)) := by
    rw [List.head?_eq_getElem?]; simp [show 0 < P.length by omega]
  have hl : P.getLast? = some (P[n - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  rcases X.eq_empty_or_nonempty with hXe | hXne
  · subst hXe
    exact hedge 0 (P[0]'(by omega)) (P[1]'(by omega)) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩
  have hconn : (Gᶜ.induce ((X.toFinset : Finset V) : Set V)).Connected := by
    rw [Set.coe_toFinset]; exact connected_of_set hX hXne
  have heven : Even P.length := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hcX : ∀ v, IsCompleteTo G v X ↔ ∀ x ∈ X.toFinset, G.Adj v x := by
    intro v; simp [IsCompleteTo]
  have hRR := StrongPerfectGraph.Wonderful.roussel_rubio (G := G) hG.1.1 hconn hP heven
    (fun v hv => by simpa using hdisj v hv) hh hl
    ((hcX _).1 (hends _ (Or.inl hh))) ((hcX _).1 (hends _ (Or.inr hl)))
  rcases hRR with ⟨i, u, w, hu, hw, h1, h2⟩ | ⟨-, a, ha, b, hb, hab, hnab, hla, hlb⟩ |
    ⟨h4, -⟩
  · exact hedge i u w hu hw ⟨(hcX u).2 h1, (hcX w).2 h2⟩
  · rw [Set.mem_toFinset] at ha hb
    have haP : a ∉ P := fun h => hdisj a h ha
    have hbP : b ∉ P := fun h => hdisj b h hb
    have hA : ∀ i (hi : i < n), G.Adj a P[i] ↔ (i = 0 ∨ i = 1 ∨ i + 1 = n) := fun i hi =>
      hla i _ (List.getElem?_eq_getElem hi)
    have hB : ∀ i (hi : i < n), G.Adj b P[i] ↔ (i = 0 ∨ i + 2 = n ∨ i + 1 = n) := fun i hi =>
      hlb i _ (List.getElem?_eq_getElem hi)
    apply hG.2.1
    refine ⟨![[P[0]'(by omega), b], [a, P[n - 1]'(by omega)],
      List.ofFn fun k : Fin (n - 2) => P[1 + (k : ℕ)]'(by omega)], ?_, ⟨2, by simp; omega⟩⟩
    have hS := seg_induced hP 1 (n - 2) (by omega) (by omega)
    have hSh := seg_head (P := P) (s := 1) (len := n - 2) (by omega) (by omega)
    have hSl := seg_last (P := P) (s := 1) (len := n - 2) (by omega) (by omega)
    have e1 : 1 + (n - 2) - 1 = n - 2 := by omega
    simp only [e1] at hSl
    have hab' : a ≠ b := hab
    apply isPrism_of
    · exact ⟨pair_induced ((hB 0 (by omega)).2 (Or.inl rfl)).symm, by simp⟩
    · exact ⟨pair_induced ((hA (n - 1) (by omega)).2 (Or.inr (Or.inr (by omega)))), by simp⟩
    · exact ⟨hS, by simp; omega⟩
    · intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact haP (h ▸ List.getElem_mem _)
      · have := ip_inj hP (by omega) (by omega) h; omega
      · exact hab' h.symm
      · exact hbP (h ▸ List.getElem_mem _)
    · intro x hx hx'
      rw [mem_seg (h := by omega)] at hx'
      obtain ⟨k, hk, hxk⟩ := hx'
      rw [hxk] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · have := ip_inj hP (by omega) (by omega) h; omega
      · exact hbP (h ▸ List.getElem_mem _)
    · intro x hx hx'
      rw [mem_seg (h := by omega)] at hx'
      obtain ⟨k, hk, hxk⟩ := hx'
      rw [hxk] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · exact haP (h ▸ List.getElem_mem _)
      · have := ip_inj hP (by omega) (by omega) h; omega
    · intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [G.adj_comm, hA 0 (by omega)]
        constructor
        · intro _; exact Or.inl ⟨rfl, rfl⟩
        · intro _; exact Or.inl rfl
      · rw [ip_adj hP (by omega) (by omega)]
        constructor
        · intro h; omega
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd (h ▸ List.getElem_mem _) haP
          · exact absurd (h ▸ List.getElem_mem _) hbP
      · constructor
        · intro h; exact absurd h.symm hnab
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd (h ▸ List.getElem_mem _) hbP
          · exact absurd (h ▸ List.getElem_mem _) haP
      · rw [hB (n - 1) (by omega)]
        constructor
        · intro _; exact Or.inr ⟨rfl, rfl⟩
        · intro _; exact Or.inr (by omega)
    · intro x hx y hy
      rw [mem_seg (h := by omega)] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      rw [hyk]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hSh, hSl]
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq]
      rcases hx with rfl | rfl
      · rw [ip_adj hP (by omega) (by omega)]
        constructor
        · intro h
          left; refine ⟨rfl, ?_⟩
          congr 1; omega
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · have := ip_inj hP (by omega) (by omega) h; omega
          · exact absurd (h ▸ List.getElem_mem _) hbP
      · rw [hB (1 + k) (by omega)]
        constructor
        · rintro (h | h | h)
          · omega
          · right; refine ⟨rfl, ?_⟩; congr 1; omega
          · omega
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd (h ▸ List.getElem_mem _) hbP
          · have := ip_inj hP (by omega) (by omega) h; omega
    · intro x hx y hy
      rw [mem_seg (h := by omega)] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      rw [hyk]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hSh, hSl]
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq]
      rcases hx with rfl | rfl
      · rw [hA (1 + k) (by omega)]
        constructor
        · rintro (h | h | h)
          · omega
          · left; refine ⟨rfl, ?_⟩; congr 1; omega
          · omega
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · have := ip_inj hP (by omega) (by omega) h; omega
          · exact absurd (h ▸ List.getElem_mem _) haP
      · rw [ip_adj hP (by omega) (by omega)]
        constructor
        · intro h
          right; refine ⟨rfl, ?_⟩; congr 1; omega
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd (h.symm ▸ List.getElem_mem _) haP
          · have := ip_inj hP (by omega) (by omega) h; omega
  · omega
end S14P
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hodd : Odd (P.length - 1)) (hlong : 6 ≤ P.length) (hdisj : ∀ v ∈ P, v ∉ X)
    (hends : ∀ v, (P.head? = some v ∨ P.getLast? = some v) → IsCompleteTo G v X)
    (hedge : ∀ (i : ℕ) (u w : V), P[i]? = some u → P[i + 1]? = some w →
      ¬ (IsCompleteTo G u X ∧ IsCompleteTo G w X)) : False :=
  S14P.c5 G hG X hX P hP hodd hlong hdisj hends hedge
