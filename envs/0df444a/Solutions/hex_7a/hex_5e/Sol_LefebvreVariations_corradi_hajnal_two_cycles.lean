-- Prove2me | solution 1 for LefebvreVariations.corradi_hajnal_two_cycles
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T09:01:40.066199+00:00
-- url     : https://prove2.me/submissions/0af30d05-eb7d-4b55-a434-de952380212f

import Mathlib

set_option autoImplicit false

open Finset

section CorradiHajnalHelpers

private structure IsWalk {n : ℕ} (G : SimpleGraph (Fin n)) (P : List (Fin n)) : Prop where
  nodup : P.Nodup
  adj : ∀ i : ℕ, (hi : i + 1 < P.length) → G.Adj P[i] P[i + 1]

private structure IsCycle {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Prop where
  len : 3 ≤ C.length
  nodup : C.Nodup
  adj : ∀ i : ℕ, (hi : i < C.length) →
    G.Adj C[i] (C.get ⟨(i + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩)

private lemma isCycle_to_finset_bijection {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)}
    (hC : IsCycle G C) :
    3 ≤ C.toFinset.card ∧
      ∃ f : ZMod C.toFinset.card → C.toFinset,
        Function.Bijective f ∧
        ∀ j : ZMod C.toFinset.card, G.Adj (f j : Fin n) (f (j + 1) : Fin n) := by
  have hcard : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.nodup
  have h3 : 3 ≤ C.toFinset.card := by rw [hcard]; exact hC.len
  have : NeZero C.toFinset.card := ⟨by omega⟩
  have h1m : 1 < C.toFinset.card := by omega
  let f : ZMod C.toFinset.card → C.toFinset := fun j =>
    ⟨C[j.val]'(by rw [← hcard]; exact ZMod.val_lt j),
      List.mem_toFinset.mpr (List.getElem_mem _)⟩
  refine ⟨h3, f, ?_, fun j => ?_⟩
  · constructor
    · intro j₁ j₂ heq
      have hval : C[j₁.val]'(by rw [← hcard]; exact ZMod.val_lt j₁) =
          C[j₂.val]'(by rw [← hcard]; exact ZMod.val_lt j₂) := congrArg Subtype.val heq
      have hinj := (List.Nodup.getElem_inj_iff hC.nodup).mp hval
      exact ZMod.val_injective C.toFinset.card hinj
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      have hi' : i < C.toFinset.card := by rw [hcard]; exact hi
      refine ⟨(i : ZMod C.toFinset.card), Subtype.ext ?_⟩
      dsimp [f]
      congr 1
      exact ZMod.val_natCast_of_lt hi'
  · dsimp [f]
    have hjlt : j.val < C.length := by rw [← hcard]; exact ZMod.val_lt j
    have h1val : (1 : ZMod C.toFinset.card).val = 1 := by
      have : (1 : ZMod C.toFinset.card) = ((1 : ℕ) : ZMod C.toFinset.card) := by simp
      rw [this, ZMod.val_natCast_of_lt h1m]
    have hj1 : (j + 1).val = (j.val + 1) % C.length := by
      rw [ZMod.val_add, h1val]
      exact congrArg ((j.val + 1) % ·) hcard
    have hadj := hC.adj j.val hjlt
    simpa [List.get_eq_getElem, hj1] using hadj

private lemma two_cycles_of_list_pair {n : ℕ} {G : SimpleGraph (Fin n)}
    {C₁ C₂ : List (Fin n)} (h₁ : IsCycle G C₁) (h₂ : IsCycle G C₂)
    (hdisj : Disjoint C₁.toFinset C₂.toFinset) :
    ∃ (cycles : Fin 2 → Finset (Fin n)),
      (∀ i, 3 ≤ (cycles i).card) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (cycles i) (cycles j)) ∧
      ∀ i, ∃ f : ZMod (cycles i).card → (cycles i),
        Function.Bijective f ∧
        ∀ j : ZMod (cycles i).card, G.Adj (f j : Fin n) (f (j + 1) : Fin n) := by
  obtain ⟨hc1, f1⟩ := isCycle_to_finset_bijection h₁
  obtain ⟨hc2, f2⟩ := isCycle_to_finset_bijection h₂
  refine ⟨![C₁.toFinset, C₂.toFinset], fun i => by fin_cases i <;> assumption, ?_, fun i => by
    fin_cases i
    · dsimp; exact f1
    · dsimp; exact f2⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]

private lemma isCycle_three {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) :
    IsCycle G [a, b, c] := by
  refine ⟨by simp, by simp [hab, hac, hbc], fun i hi => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  rw [List.get_eq_getElem]
  interval_cases i <;> simpa using ‹_›

private lemma isCycle_four {n : ℕ} {G : SimpleGraph (Fin n)} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) :
    IsCycle G [a, b, c, d] := by
  refine ⟨by simp, by simp [hab, hac, had, hbc, hbd, hcd], fun i hi => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  rw [List.get_eq_getElem]
  interval_cases i <;> simpa using ‹_›

private lemma exists_longest_walk_in {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    ∃ P : List (Fin n), (∀ x ∈ P, x ∈ S) ∧ IsWalk G P ∧ 1 ≤ P.length ∧
      ∀ Q : List (Fin n), (∀ x ∈ Q, x ∈ S) → IsWalk G Q → Q.length ≤ P.length := by
  classical
  let ks : Finset ℕ := (Finset.range (n + 1)).filter fun k =>
    ∃ P : List (Fin n), P.length = k ∧ (∀ x ∈ P, x ∈ S) ∧ IsWalk G P
  have h1mem : 1 ∈ ks := by
    have hn1 : 1 ≤ n := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Finset.card_fin n)
      omega
    obtain ⟨v, hv⟩ := hS
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), [v], rfl, fun x hx => ?_,
      ⟨List.nodup_singleton v, fun i hi => by simp at hi⟩⟩
    simp at hx; rwa [hx]
  have hne : ks.Nonempty := ⟨1, h1mem⟩
  obtain ⟨P, _, hPS, hPW⟩ := (mem_filter.mp (max'_mem ks hne)).2
  refine ⟨P, hPS, hPW, ?_, fun Q hQS hQW => ?_⟩
  · have := le_max' ks 1 h1mem; omega
  · have hQlen : Q.length ≤ n := by
      calc Q.length = Q.toFinset.card := (List.toFinset_card_of_nodup hQW.nodup).symm
        _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
        _ = n := card_fin n
    have hQmem : Q.length ∈ ks :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), Q, rfl, hQS, hQW⟩
    have := le_max' ks Q.length hQmem; omega

private lemma exists_cycle_of_min_deg_ge_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hS : S.Nonempty) (hdeg : ∀ v ∈ S, 2 ≤ (S.filter (G.Adj v)).card) :
    ∃ C : List (Fin n), IsCycle G C ∧ ∀ x ∈ C, x ∈ S := by
  obtain ⟨P, hPS, hPW, hP1, hPmax⟩ := exists_longest_walk_in G S hS
  let u := P[P.length - 1]'(by omega)
  have huS : u ∈ S := hPS u (List.getElem_mem _)
  have hnbr_in_P : ∀ w ∈ S, G.Adj u w → w ∈ P := by
    intro w hwS huw
    by_contra hnot
    let Q := P ++ [w]
    have hQS : ∀ x ∈ Q, x ∈ S := fun x hx => by
      simp only [Q, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl <;> [exact hPS x hx; exact hwS]
    have hQnd : Q.Nodup := List.nodup_append.mpr ⟨hPW.nodup, List.nodup_singleton w,
      fun a ha b hb heq => by simp at hb; subst hb; subst heq; exact hnot ha⟩
    have hQadj : ∀ i : ℕ, (hi : i + 1 < Q.length) → G.Adj Q[i] Q[i + 1] := fun i hi => by
      simp only [Q, List.length_append, List.length_singleton] at hi
      by_cases hiP : i + 1 < P.length
      · simp only [Q, List.getElem_append_left (by omega : i < P.length),
          List.getElem_append_left hiP]
        exact hPW.adj i hiP
      · have hi_eq : i = P.length - 1 := by omega
        subst hi_eq
        simp only [Q, List.getElem_append_left (by omega : P.length - 1 < P.length),
          List.getElem_append_right (by omega : P.length ≤ P.length - 1 + 1)]
        have hzero : P.length - 1 + 1 - P.length = 0 := by omega
        simpa [hzero] using huw
    have hle := hPmax Q hQS ⟨hQnd, hQadj⟩
    simp only [Q, List.length_append, List.length_singleton] at hle; omega
  let idxSet : Finset (Fin P.length) := univ.filter fun i => G.Adj u P[i.1]
  have hidx_inj : Set.InjOn (fun i : Fin P.length => P[i.1]) idxSet := fun i _ j _ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hPW.nodup).mp heq)
  have hsub_nbr : S.filter (G.Adj u) ⊆ idxSet.image (fun i : Fin P.length => P[i.1]) := by
    intro w hw
    rcases mem_filter.mp hw with ⟨hwS, huw⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hnbr_in_P w hwS huw)
    exact mem_image.mpr ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, huw⟩, rfl⟩
  have hidx_card : 2 ≤ idxSet.card := by
    rw [← card_image_of_injOn hidx_inj]
    exact (hdeg u huS).trans (card_le_card hsub_nbr)
  have hidx_ne : idxSet.Nonempty := card_pos.mp (by omega)
  let i₀ := idxSet.min' hidx_ne
  have hi₀_mem : i₀ ∈ idxSet := min'_mem idxSet hidx_ne
  have hi₀_adj : G.Adj u P[i₀.1] := (mem_filter.mp hi₀_mem).2
  have hne_last : ∀ j ∈ idxSet, j.1 < P.length - 1 := fun j hj => by
    have hadj := (mem_filter.mp hj).2
    have hne : j.1 ≠ P.length - 1 := fun h => by
      have : P[j.1] = u := by congr 1
      rw [this] at hadj; exact G.loopless.irrefl u hadj
    omega
  have hi₀_le : i₀.1 + 2 < P.length := by
    obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi₀_mem]; omega :
      0 < (idxSet.erase i₀).card)
    have hj_ne : i₀ ≠ j := (mem_erase.mp hj).1.symm
    have hj_mem : j ∈ idxSet := (mem_erase.mp hj).2
    have hi₀_lt_j : i₀.1 < j.1 := by
      have := min'_le idxSet j hj_mem
      have : i₀.1 ≠ j.1 := fun h => hj_ne (Fin.ext h)
      omega
    have hj_lt := hne_last j hj_mem
    omega
  let C := P.drop i₀.1
  refine ⟨C, ⟨?_, hPW.nodup.drop, fun i hi => ?_⟩, fun x hx => hPS x (List.mem_of_mem_drop hx)⟩
  · dsimp [C]; rw [List.length_drop]; omega
  · simp only [C, List.length_drop] at hi
    rw [List.get_eq_getElem]; dsimp only
    simp only [C, List.length_drop]
    by_cases hi1 : i + 1 < P.length - i₀.1
    · simp only [Nat.mod_eq_of_lt hi1, List.getElem_drop]
      simpa [Nat.add_assoc] using hPW.adj (i₀.1 + i) (by omega)
    · have hmod0 : (i + 1) % (P.length - i₀.1) = 0 := by
        rw [show i + 1 = P.length - i₀.1 by omega, Nat.mod_self]
      simp only [hmod0, List.getElem_drop, Nat.add_zero]
      have heq_last : i₀.1 + i = P.length - 1 := by omega
      simpa [u, heq_last] using hi₀_adj

private lemma nat_add_mod_inj {L i a b : ℕ} (hL : 0 < L) (ha : a < L) (hb : b < L)
    (h : (i + a) % L = (i + b) % L) : a = b := by
  wlog hab : a ≤ b
  · exact (this hL hb ha h.symm (Nat.le_of_not_ge hab)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hd : d < L := by omega
  let r := (i + a) % L
  have hr : r < L := Nat.mod_lt _ hL
  have hmod : (r + d) % L = r := by
    dsimp [r]; rw [Nat.mod_add_mod, Nat.add_assoc, ← h]
  by_cases hlt : r + d < L
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hlt2 : r + d - L < L := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hmod
    omega

private lemma slice_arc_cycle {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)}
    (hC : IsCycle G C) {i k : ℕ} (hi : i < C.length) (hk2 : 2 ≤ k) (hk_lt : k < C.length)
    (hadj : G.Adj (C.get ⟨(i + k) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩) C[i]) :
    IsCycle G (List.ofFn fun t : Fin (k + 1) =>
      C.get ⟨(i + t.1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩) := by
  have hm0 : 0 < C.length := Nat.zero_lt_of_lt hi
  let arc := List.ofFn fun t : Fin (k + 1) => C.get ⟨(i + t.1) % C.length, Nat.mod_lt _ hm0⟩
  have hlen : arc.length = k + 1 := List.length_ofFn
  refine ⟨by rw [hlen]; omega, ?_, fun j hj => ?_⟩
  · dsimp [arc]; rw [List.nodup_ofFn]
    intro a b hab
    exact Fin.ext (nat_add_mod_inj hm0 (by omega) (by omega)
      ((List.Nodup.getElem_inj_iff hC.nodup).mp hab))
  · simp only [List.length_ofFn] at hj
    rw [List.get_eq_getElem]; dsimp only
    simp only [List.length_ofFn]
    by_cases hj1 : j + 1 < k + 1
    · simp only [Nat.mod_eq_of_lt hj1, List.getElem_ofFn, List.get_eq_getElem]
      have had := hC.adj ((i + j) % C.length) (Nat.mod_lt _ hm0)
      have hm1 : (((i + j) % C.length + 1) % C.length) = (i + (j + 1)) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [List.get_eq_getElem] at had
      have hstep : C[((i + j) % C.length + 1) % C.length]'(Nat.mod_lt _ hm0) =
          C[(i + (j + 1)) % C.length]'(Nat.mod_lt _ hm0) := by congr 1
      rw [← hstep]; exact had
    · have hjk : j = k := by omega
      have hmod0 : (j + 1) % (k + 1) = 0 := by rw [show j + 1 = k + 1 by omega, Nat.mod_self]
      simp only [hmod0, List.getElem_ofFn, List.get_eq_getElem, Nat.add_zero, Nat.mod_eq_of_lt hi]
      rw [List.get_eq_getElem] at hadj
      simpa [hjk] using hadj

private lemma outside_arc_cycle {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)}
    (hC : IsCycle G C) {x : Fin n} (hx : x ∉ C) {i k : ℕ}
    (hi : i < C.length) (hk1 : 1 ≤ k) (hk_lt : k < C.length)
    (hx1 : G.Adj x C[i])
    (hx2 : G.Adj x (C.get ⟨(i + k) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩)) :
    IsCycle G (x :: List.ofFn fun t : Fin (k + 1) =>
      C.get ⟨(i + t.1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩) := by
  have hm0 : 0 < C.length := Nat.zero_lt_of_lt hi
  let arc := List.ofFn fun t : Fin (k + 1) => C.get ⟨(i + t.1) % C.length, Nat.mod_lt _ hm0⟩
  have harc_len : arc.length = k + 1 := List.length_ofFn
  have harc_nd : arc.Nodup := by
    dsimp [arc]; rw [List.nodup_ofFn]
    intro a b hab
    exact Fin.ext (nat_add_mod_inj hm0 (by omega) (by omega)
      ((List.Nodup.getElem_inj_iff hC.nodup).mp hab))
  have hx_not_arc : x ∉ arc := fun hmem => by
    simp only [arc, List.mem_ofFn, List.get_eq_getElem] at hmem
    obtain ⟨t, rfl⟩ := hmem; exact hx (List.getElem_mem _)
  refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hx_not_arc, harc_nd⟩, fun j hj => ?_⟩
  simp only [List.length_cons, List.length_ofFn] at hj
  rw [List.get_eq_getElem]; dsimp only
  simp only [List.length_cons, List.length_ofFn]
  cases j with
  | zero =>
    have hmod1 : (0 + 1) % (k + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod1, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn,
      List.get_eq_getElem, Nat.add_zero, Nat.mod_eq_of_lt hi]
    exact hx1
  | succ j =>
    by_cases hj1 : j + 1 < k + 1
    · have hj2 : j + 1 + 1 < k + 2 := by omega
      simp only [Nat.mod_eq_of_lt hj2, List.getElem_cons_succ, List.getElem_ofFn, List.get_eq_getElem]
      have had := hC.adj ((i + j) % C.length) (Nat.mod_lt _ hm0)
      have hm1 : (((i + j) % C.length + 1) % C.length) = (i + (j + 1)) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [List.get_eq_getElem] at had
      have hstep : C[((i + j) % C.length + 1) % C.length]'(Nat.mod_lt _ hm0) =
          C[(i + (j + 1)) % C.length]'(Nat.mod_lt _ hm0) := by congr 1
      rw [← hstep]; exact had
    · have hjk : j = k := by omega
      have hmod0 : (j + 1 + 1) % (k + 2) = 0 := by rw [show j + 1 + 1 = k + 2 by omega, Nat.mod_self]
      simp only [hmod0, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_ofFn,
        List.get_eq_getElem]
      rw [List.get_eq_getElem] at hx2
      simpa [hjk] using hx2.symm

private lemma walk_take_cycle {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : IsWalk G P) {k : ℕ} (hk2 : 2 ≤ k) (hk_lt : k < P.length)
    (hadj : G.Adj P[k] P[0]) :
    IsCycle G (P.take (k + 1)) := by
  have hlen : (P.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  refine ⟨by rw [hlen]; omega, hP.nodup.take, fun i hi => ?_⟩
  rw [hlen] at hi
  rw [List.get_eq_getElem]; dsimp only
  simp only [hlen]
  by_cases hi1 : i + 1 < k + 1
  · simp only [Nat.mod_eq_of_lt hi1, List.getElem_take]
    exact hP.adj i (by omega)
  · have hik : i = k := by omega
    have hmod0 : (i + 1) % (k + 1) = 0 := by rw [show i + 1 = k + 1 by omega, Nat.mod_self]
    simp only [hmod0, List.getElem_take]
    subst hik; exact hadj

private lemma walk_sub_cycle {n : ℕ} {G : SimpleGraph (Fin n)} {P : List (Fin n)}
    (hP : IsWalk G P) {a b : ℕ} (hab2 : a + 2 ≤ b) (hb_lt : b < P.length)
    (hadj : G.Adj P[b] P[a]) :
    IsCycle G ((P.drop a).take (b - a + 1)) := by
  let Q := (P.drop a).take (b - a + 1)
  have hlen : Q.length = b - a + 1 := by
    dsimp [Q]; rw [List.length_take, List.length_drop]; omega
  refine ⟨by rw [hlen]; omega, hP.nodup.drop.take, fun i hi => ?_⟩
  rw [hlen] at hi
  rw [List.get_eq_getElem]; dsimp only
  simp only [show ((P.drop a).take (b - a + 1)).length = b - a + 1 from hlen]
  by_cases hi1 : i + 1 < b - a + 1
  · simp only [Nat.mod_eq_of_lt hi1, List.getElem_take, List.getElem_drop]
    simpa [Nat.add_assoc] using hP.adj (a + i) (by omega)
  · have hmod0 : (i + 1) % (b - a + 1) = 0 := by rw [show i + 1 = b - a + 1 by omega, Nat.mod_self]
    simp only [hmod0, List.getElem_take, List.getElem_drop]
    have hab_eq : a + i = b := by omega
    simpa [Nat.add_zero, hab_eq] using hadj

private lemma two_disj_cycles_of_triangle_and_x1 {n : ℕ} {G : SimpleGraph (Fin n)}
    {x₀ x₁ xr a b c : Fin n}
    (hdisj : ∀ u ∈ ({x₀, x₁, xr} : Finset (Fin n)), ∀ v ∈ ({a, b, c} : Finset (Fin n)), u ≠ v)
    (hx01 : x₀ ≠ x₁) (hx0r : x₀ ≠ xr) (hx1r : x₁ ≠ xr)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h01 : G.Adj x₀ x₁) (h0a : G.Adj x₀ a) (h1a : G.Adj x₁ a)
    (hrb : G.Adj xr b) (hrc : G.Adj xr c) (hbc_adj : G.Adj b c) :
    ∃ (cycles : Fin 2 → Finset (Fin n)),
      (∀ i, 3 ≤ (cycles i).card) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (cycles i) (cycles j)) ∧
      ∀ i, ∃ f : ZMod (cycles i).card → (cycles i),
        Function.Bijective f ∧
        ∀ j : ZMod (cycles i).card, G.Adj (f j : Fin n) (f (j + 1) : Fin n) := by
  have C1 := isCycle_three hx01 (hdisj x₀ (by simp) a (by simp))
    (hdisj x₁ (by simp) a (by simp)) h01 h1a h0a.symm
  have C2 := isCycle_three (hdisj xr (by simp) b (by simp))
    (hdisj xr (by simp) c (by simp)) hbc hrb hbc_adj hrc.symm
  refine two_cycles_of_list_pair C1 C2 ?_
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert, mem_singleton] at hv1 hv2
  rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2
  · exact hx0r (h1.symm.trans h2)
  · exact hdisj x₀ (by simp) b (by simp) (h1.symm.trans h2)
  · exact hdisj x₀ (by simp) c (by simp) (h1.symm.trans h2)
  · exact hx1r (h1.symm.trans h2)
  · exact hdisj x₁ (by simp) b (by simp) (h1.symm.trans h2)
  · exact hdisj x₁ (by simp) c (by simp) (h1.symm.trans h2)
  · exact (hdisj xr (by simp) a (by simp)).symm (h1.symm.trans h2)
  · exact hab (h1.symm.trans h2)
  · exact hac (h1.symm.trans h2)

end CorradiHajnalHelpers

theorem solution (n : ℕ) (hn : 6 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, 4 ≤ G.degree v) :
    ∃ (cycles : Fin 2 → Finset (Fin n)),
      (∀ i, 3 ≤ (cycles i).card) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (cycles i) (cycles j)) ∧
      ∀ i, ∃ f : ZMod (cycles i).card → (cycles i),
        Function.Bijective f ∧
        ∀ j : ZMod (cycles i).card,
          G.Adj (f j : Fin n) (f (j + 1) : Fin n) := by
  classical
  have huniv_ne : (univ : Finset (Fin n)).Nonempty :=
    card_pos.mp (by rw [card_fin]; omega)
  have hdeg_univ : ∀ v ∈ (univ : Finset (Fin n)), 2 ≤ ((univ : Finset (Fin n)).filter (G.Adj v)).card := by
    intro v _
    have h4 := hmin v
    rw [← G.card_neighborFinset_eq_degree] at h4
    have heq : (univ : Finset (Fin n)).filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [heq]; omega
  obtain ⟨C0, hC0, _⟩ := exists_cycle_of_min_deg_ge_two G univ huniv_ne hdeg_univ
  let ex_wit : ∃ m : ℕ, ∃ C : List (Fin n), IsCycle G C ∧ C.length = m := ⟨C0.length, C0, hC0, rfl⟩
  let L0 := Nat.find ex_wit
  obtain ⟨C, hC, hCL⟩ := Nat.find_spec ex_wit
  have hC_min : ∀ C' : List (Fin n), IsCycle G C' → C.length ≤ C'.length := fun C' hC' => by
    rw [hCL]; exact Nat.find_min' ex_wit ⟨C', hC', rfl⟩
  let VC := C.toFinset
  let H := univ \ VC
  have hdeg_split : ∀ x : Fin n,
      (H.filter (G.Adj x)).card + (VC.filter (G.Adj x)).card = G.degree x := fun x => by
    have heq : (H.filter (G.Adj x)) ∪ (VC.filter (G.Adj x)) = G.neighborFinset x := by
      ext y; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, H, VC]; tauto
    have hdisj : Disjoint (H.filter (G.Adj x)) (VC.filter (G.Adj x)) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      exact (mem_sdiff.mp (mem_filter.mp hy1).1).2 (mem_filter.mp hy2).1
    rw [← card_union_of_disjoint hdisj, heq, G.card_neighborFinset_eq_degree]
  by_cases hL4 : 4 ≤ C.length
  · have hVC_card : VC.card = C.length := List.toFinset_card_of_nodup hC.nodup
    have hH_ne : H.Nonempty := by
      by_contra hH_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hH_empty
      have hVC_univ : VC = univ := by
        ext v; refine ⟨fun _ => mem_univ v, fun hv => ?_⟩
        by_contra hnv
        have : v ∈ H := mem_sdiff.mpr ⟨hv, hnv⟩
        rw [hH_empty] at this; exact absurd this (notMem_empty v)
      let u := C[0]'(by omega)
      let forb : Finset (Fin n) := {u, C[1]'(by omega), C[C.length - 1]'(by omega)}
      have hsub_forb : (G.neighborFinset u \ forb).Nonempty := by
        have h1 : 4 ≤ (G.neighborFinset u).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin u
        have h2 : forb.card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
        have h3 : (G.neighborFinset u ∩ forb).card ≤ forb.card := card_le_card inter_subset_right
        have h4 := card_sdiff_add_card_inter (G.neighborFinset u) forb
        exact card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hsub_forb
      rcases mem_sdiff.mp hw with ⟨hw_nbr, hw_not⟩
      have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw_nbr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hVC_univ ▸ mem_univ w))
      simp only [forb, mem_insert, mem_singleton, not_or] at hw_not
      have hj0 : j ≠ 0 := fun h => hw_not.1 (by subst h; rfl)
      have hj1 : j ≠ 1 := fun h => hw_not.2.1 (by subst h; rfl)
      have hj_last : j ≠ C.length - 1 := fun h => hw_not.2.2 (by subst h; rfl)
      by_cases hhalf : 2 * j ≤ C.length
      · have hCy := slice_arc_cycle hC (i := 0) (k := j) (by omega) (by omega) (by omega) (by
          simpa [List.get_eq_getElem, Nat.mod_eq_of_lt hj] using huw.symm)
        have hle := hC_min _ hCy; simp only [List.length_ofFn] at hle; omega
      · have hCy := slice_arc_cycle hC (i := j) (k := C.length - j) hj (by omega) (by omega) (by
          have hmod0 : (j + (C.length - j)) % C.length = 0 := by
            rw [show j + (C.length - j) = C.length by omega, Nat.mod_self]
          simpa [u, List.get_eq_getElem, hmod0] using huw)
        have hle := hC_min _ hCy; simp only [List.length_ofFn] at hle; omega
    have h_nbr_le2 : ∀ x ∈ H, (VC.filter (G.Adj x)).card ≤ 2 := by
      intro x hx
      have hxC : x ∉ C := fun h => (mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
      by_contra hgt
      have h3 : 3 ≤ (VC.filter (G.Adj x)).card := by omega
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (VC.filter (G.Adj x)).card)
      obtain ⟨v1, hv1⟩ := card_pos.mp (by rw [card_erase_of_mem hv0]; omega)
      obtain ⟨v2, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hv1, card_erase_of_mem hv0]; omega)
      have hv1_ne : v1 ≠ v0 := (mem_erase.mp hv1).1
      have hv1_m := (mem_erase.mp hv1).2
      have hv2_ne1 : v2 ≠ v1 := (mem_erase.mp hv2).1
      have hv2_ne0 : v2 ≠ v0 := (mem_erase.mp (mem_erase.mp hv2).2).1
      have hv2_m := (mem_erase.mp (mem_erase.mp hv2).2).2
      obtain ⟨k0, hk0, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_filter.mp hv0).1)
      obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_filter.mp hv1_m).1)
      obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_filter.mp hv2_m).1)
      have hk01 : k0 ≠ k1 := fun h => hv1_ne (by subst h; rfl)
      have hk02 : k0 ≠ k2 := fun h => hv2_ne0 (by subst h; rfl)
      have hk12 : k1 ≠ k2 := fun h => hv2_ne1 (by subst h; rfl)
      have ha0 : G.Adj x C[k0] := (mem_filter.mp hv0).2
      have ha1 : G.Adj x C[k1] := (mem_filter.mp hv1_m).2
      have ha2 : G.Adj x C[k2] := (mem_filter.mp hv2_m).2
      have hsort : ∀ (a b c : ℕ) (ha : a < C.length) (hb : b < C.length) (hc : c < C.length),
          a < b → b < c → G.Adj x C[a] → G.Adj x C[b] → G.Adj x C[c] → False := by
        intro a b c ha hb hc hab hbc hada hadb hadc
        have hgap : b - a ≤ C.length / 3 ∨ c - b ≤ C.length / 3 ∨
            C.length - c + a ≤ C.length / 3 := by omega
        rcases hgap with hg | hg | hg
        · have hCy := outside_arc_cycle hC hxC ha (k := b - a) (by omega) (by omega) hada (by
            have hm : (a + (b - a)) % C.length = b := by
              rw [show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
            simpa [List.get_eq_getElem, hm] using hadb)
          have hle := hC_min _ hCy; simp only [List.length_cons, List.length_ofFn] at hle; omega
        · have hCy := outside_arc_cycle hC hxC hb (k := c - b) (by omega) (by omega) hadb (by
            have hm : (b + (c - b)) % C.length = c := by
              rw [show b + (c - b) = c by omega, Nat.mod_eq_of_lt hc]
            simpa [List.get_eq_getElem, hm] using hadc)
          have hle := hC_min _ hCy; simp only [List.length_cons, List.length_ofFn] at hle; omega
        · have hCy := outside_arc_cycle hC hxC hc (k := C.length - c + a) (by omega) (by omega) hadc (by
            have hm : (c + (C.length - c + a)) % C.length = a := by
              rw [show c + (C.length - c + a) = C.length + a by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt ha]
            simpa [List.get_eq_getElem, hm] using hada)
          have hle := hC_min _ hCy; simp only [List.length_cons, List.length_ofFn] at hle; omega
      rcases lt_or_gt_of_ne hk01 with h01 | h01 <;>
        rcases lt_or_gt_of_ne hk02 with h02 | h02 <;>
        rcases lt_or_gt_of_ne hk12 with h12 | h12
      · exact hsort k0 k1 k2 hk0 hk1 hk2 h01 h12 ha0 ha1 ha2
      · exact hsort k0 k2 k1 hk0 hk2 hk1 h02 h12 ha0 ha2 ha1
      · omega
      · exact hsort k2 k0 k1 hk2 hk0 hk1 h02 h01 ha2 ha0 ha1
      · exact hsort k1 k0 k2 hk1 hk0 hk2 h01 h02 ha1 ha0 ha2
      · omega
      · exact hsort k1 k2 k0 hk1 hk2 hk0 h12 h02 ha1 ha2 ha0
      · exact hsort k2 k1 k0 hk2 hk1 hk0 h12 h01 ha2 ha1 ha0
    have hdeg_H : ∀ x ∈ H, 2 ≤ (H.filter (G.Adj x)).card := fun x hx => by
      have hsp := hdeg_split x; have hm := hmin x; have hl := h_nbr_le2 x hx; omega
    obtain ⟨C₂, hC₂, hC₂H⟩ := exists_cycle_of_min_deg_ge_two G H hH_ne hdeg_H
    refine two_cycles_of_list_pair hC hC₂ ?_
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp (hC₂H x (List.mem_toFinset.mp hx2))).2 hx1
  · have hC3 : C.length = 3 := by have := hC.len; omega
    have hVC_card : VC.card = 3 := by rw [List.toFinset_card_of_nodup hC.nodup, hC3]
    have hH_card : 3 ≤ H.card := by
      dsimp [H]
      have := card_sdiff_add_card_inter (univ : Finset (Fin n)) VC
      rw [univ_inter, card_fin, hVC_card] at this; omega
    have hH_ne : H.Nonempty := card_pos.mp (by omega)
    by_cases hHcyc : ∃ C₂ : List (Fin n), IsCycle G C₂ ∧ ∀ x ∈ C₂, x ∈ H
    · obtain ⟨C₂, hC₂, hC₂H⟩ := hHcyc
      refine two_cycles_of_list_pair hC hC₂ ?_
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (mem_sdiff.mp (hC₂H x (List.mem_toFinset.mp hx2))).2 hx1
    · let a := C[0]'(by omega)
      let b := C[1]'(by omega)
      let c := C[2]'(by omega)
      have hCeq : C = [a, b, c] := List.ext_getElem hC3 (fun i hi _ => by rw [hC3] at hi; interval_cases i <;> rfl)
      have hab : a ≠ b := mt (List.Nodup.getElem_inj_iff hC.nodup).mp (by omega)
      have hac : a ≠ c := mt (List.Nodup.getElem_inj_iff hC.nodup).mp (by omega)
      have hbc : b ≠ c := mt (List.Nodup.getElem_inj_iff hC.nodup).mp (by omega)
      have hadj_ab : G.Adj a b := by simpa [a, b, List.get_eq_getElem, hC3] using hC.adj 0 (by omega)
      have hadj_bc : G.Adj b c := by simpa [b, c, List.get_eq_getElem, hC3] using hC.adj 1 (by omega)
      have hadj_ca : G.Adj c a := by simpa [c, a, List.get_eq_getElem, hC3] using hC.adj 2 (by omega)
      have hVC_eq : VC = {a, b, c} := by dsimp [VC]; rw [hCeq]; simp
      have hdeg_H1 : ∀ x ∈ H, 1 ≤ (H.filter (G.Adj x)).card := fun x hx => by
        have hsp := hdeg_split x; have hm := hmin x
        have hvc : (VC.filter (G.Adj x)).card ≤ 3 := (card_filter_le _ _).trans_eq hVC_card
        omega
      have hleaf_abc : ∀ u ∈ H, (H.filter (G.Adj u)).card ≤ 1 →
          G.Adj u a ∧ G.Adj u b ∧ G.Adj u c := fun u hu hle1 => by
        have hsp := hdeg_split u; have hm := hmin u
        have hvc3 : (VC.filter (G.Adj u)).card = 3 := by
          have := (card_filter_le VC (G.Adj u)).trans_eq hVC_card; omega
        have heq := eq_of_subset_of_card_le (filter_subset (G.Adj u) VC) (by omega)
        have haV : a ∈ VC := by simp [hVC_eq]
        have hbV : b ∈ VC := by simp [hVC_eq]
        have hcV : c ∈ VC := by simp [hVC_eq]
        exact ⟨(mem_filter.mp (heq.symm ▸ haV)).2,
          (mem_filter.mp (heq.symm ▸ hbV)).2,
          (mem_filter.mp (heq.symm ▸ hcV)).2⟩
      obtain ⟨P, hPH, hPW, hP1, hPmax⟩ := exists_longest_walk_in G H hH_ne
      have hP2 : 2 ≤ P.length := by
        by_contra hlt
        have hPlen1 : P.length = 1 := by omega
        let u := P[0]'(by omega)
        obtain ⟨w, hw⟩ := card_pos.mp (hdeg_H1 u (hPH u (List.getElem_mem _)))
        rcases mem_filter.mp hw with ⟨hwH, huw⟩
        have hwu : w ≠ u := fun h => G.loopless.irrefl u (h ▸ huw)
        let Q := [u, w]
        have hle := hPmax Q (fun x hx => by
          simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> [exact hPH u (List.getElem_mem _); exact hwH])
          ⟨by simp [Q, hwu.symm], fun i hi => by
            simp only [Q, List.length_cons, List.length_nil] at hi
            have : i = 0 := by omega
            subst this; exact huw⟩
        simp only [Q, List.length_cons, List.length_nil, hPlen1] at hle; omega
      let x₀ := P[0]'(by omega)
      let x₁ := P[1]'(by omega)
      let xr := P[P.length - 1]'(by omega)
      have hx0H : x₀ ∈ H := hPH x₀ (List.getElem_mem _)
      have hx1H : x₁ ∈ H := hPH x₁ (List.getElem_mem _)
      have hxrH : xr ∈ H := hPH xr (List.getElem_mem _)
      have hx01 : x₀ ≠ x₁ := mt (List.Nodup.getElem_inj_iff hPW.nodup).mp (by omega)
      have hx0_leaf : (H.filter (G.Adj x₀)).card ≤ 1 := by
        by_contra hgt
        have hx1_mem : x₁ ∈ H.filter (G.Adj x₀) := mem_filter.mpr ⟨hx1H, hPW.adj 0 (by omega)⟩
        obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hx1_mem]; omega :
          0 < ((H.filter (G.Adj x₀)).erase x₁).card)
        have hwx1 : w ≠ x₁ := (mem_erase.mp hw).1
        rcases mem_filter.mp (mem_erase.mp hw).2 with ⟨hwH, hx0w⟩
        by_cases hwP : w ∈ P
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP
          have hk0 : k ≠ 0 := fun h => G.loopless.irrefl x₀ (by convert hx0w using 2; simp [h])
          have hk1 : k ≠ 1 := fun h => hwx1 (by subst h; rfl)
          exact hHcyc ⟨P.take (k + 1), walk_take_cycle hPW (by omega) hk hx0w.symm,
            fun z hz => hPH z (List.mem_of_mem_take hz)⟩
        · let Q := w :: P
          have hQnd : Q.Nodup := List.nodup_cons.mpr ⟨hwP, hPW.nodup⟩
          have hQadj : ∀ i : ℕ, (hi : i + 1 < Q.length) → G.Adj Q[i] Q[i + 1] := fun i hi => by
            cases i with
            | zero => exact hx0w.symm
            | succ j => exact hPW.adj j (by simpa [Q] using hi)
          have hle := hPmax Q (fun z hz => by
            simp only [Q, List.mem_cons] at hz; rcases hz with rfl | hz; exact hwH; exact hPH z hz) ⟨hQnd, hQadj⟩
          simp only [Q, List.length_cons] at hle; omega
      have hxr_leaf : (H.filter (G.Adj xr)).card ≤ 1 := by
        by_contra hgt
        let xp := P[P.length - 2]'(by omega)
        have hxpH : xp ∈ H := hPH xp (List.getElem_mem _)
        have hsub : P.length - 2 + 1 = P.length - 1 := by omega
        have hxp_adj : G.Adj xr xp := by simpa [xr, xp, hsub] using (hPW.adj (P.length - 2) (by omega)).symm
        have hxp_mem : xp ∈ H.filter (G.Adj xr) := mem_filter.mpr ⟨hxpH, hxp_adj⟩
        obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hxp_mem]; omega :
          0 < ((H.filter (G.Adj xr)).erase xp).card)
        have hwxp : w ≠ xp := (mem_erase.mp hw).1
        rcases mem_filter.mp (mem_erase.mp hw).2 with ⟨hwH, hxrw⟩
        by_cases hwP : w ∈ P
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP
          have hk_last : k ≠ P.length - 1 := fun h => G.loopless.irrefl xr (by convert hxrw using 2; simp [h])
          have hk_prev : k ≠ P.length - 2 := fun h => hwxp (by subst h; rfl)
          exact hHcyc ⟨(P.drop k).take (P.length - 1 - k + 1),
            walk_sub_cycle hPW (by omega) (by omega) hxrw,
            fun z hz => hPH z (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩
        · let Q := P ++ [w]
          have hQnd : Q.Nodup := List.nodup_append.mpr ⟨hPW.nodup, List.nodup_singleton w,
            fun u hu v hv heq => by simp at hv; subst hv; subst heq; exact hwP hu⟩
          have hQadj : ∀ i : ℕ, (hi : i + 1 < Q.length) → G.Adj Q[i] Q[i + 1] := fun i hi => by
            simp only [Q, List.length_append, List.length_singleton] at hi
            by_cases hiP : i + 1 < P.length
            · simp only [Q, List.getElem_append_left (by omega : i < P.length),
                List.getElem_append_left hiP]
              exact hPW.adj i hiP
            · have heq : i = P.length - 1 := by omega
              subst heq
              simp only [Q, List.getElem_append_left (by omega : P.length - 1 < P.length),
                List.getElem_append_right (by omega : P.length ≤ P.length - 1 + 1)]
              have hz : P.length - 1 + 1 - P.length = 0 := by omega
              simpa [hz] using hxrw
          have hle := hPmax Q (fun z hz => by
            simp only [Q, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl; exact hPH z hz; exact hwH) ⟨hQnd, hQadj⟩
          simp only [Q, List.length_append, List.length_singleton] at hle; omega
      obtain ⟨hx0a, hx0b, hx0c⟩ := hleaf_abc x₀ hx0H hx0_leaf
      obtain ⟨hxra, hxrb, hxrc⟩ := hleaf_abc xr hxrH hxr_leaf
      by_cases hP3 : 3 ≤ P.length
      · have hx0r : x₀ ≠ xr := mt (List.Nodup.getElem_inj_iff hPW.nodup).mp (by omega)
        have hx1r : x₁ ≠ xr := mt (List.Nodup.getElem_inj_iff hPW.nodup).mp (by omega)
        have hdisj_33 : ∀ u ∈ ({x₀, x₁, xr} : Finset (Fin n)),
            ∀ v ∈ ({a, b, c} : Finset (Fin n)), u ≠ v := by
          intro u hu v hv heq; subst heq
          have huH : u ∈ H := by
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          exact (mem_sdiff.mp huH).2 (hVC_eq ▸ hv)
        by_cases ha1 : G.Adj x₁ a
        · exact two_disj_cycles_of_triangle_and_x1 hdisj_33 hx01 hx0r hx1r hab hac hbc
            (hPW.adj 0 (by omega)) hx0a ha1 hxrb hxrc hadj_bc
        · by_cases hb1 : G.Adj x₁ b
          · exact two_disj_cycles_of_triangle_and_x1 (fun u hu v hv =>
                hdisj_33 u hu v (by simp only [mem_insert, mem_singleton] at hv ⊢; tauto))
              hx01 hx0r hx1r hab.symm hbc hac
              (hPW.adj 0 (by omega)) hx0b hb1 hxra hxrc hadj_ca.symm
          · by_cases hc1 : G.Adj x₁ c
            · exact two_disj_cycles_of_triangle_and_x1 (fun u hu v hv =>
                  hdisj_33 u hu v (by simp only [mem_insert, mem_singleton] at hv ⊢; tauto))
                hx01 hx0r hx1r hac.symm hbc.symm hab
                (hPW.adj 0 (by omega)) hx0c hc1 hxra hxrb hadj_ab
            · have hVC_empty : (VC.filter (G.Adj x₁)).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro v hv hadj
                rw [hVC_eq] at hv; simp only [mem_insert, mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> contradiction
              have hx1_H4 : 4 ≤ (H.filter (G.Adj x₁)).card := by
                have := hdeg_split x₁; have := hmin x₁; omega
              let x₂ := P[2]'(by omega)
              have hx2_mem : x₂ ∈ H := hPH x₂ (List.getElem_mem _)
              have hz_ex : ((H.filter (G.Adj x₁)).erase x₀ |>.erase x₂).Nonempty := by
                refine card_pos.mp ?_
                have h1 : (H.filter (G.Adj x₁)).card ≤ ((H.filter (G.Adj x₁)).erase x₀).card + 1 := by
                  by_cases h : x₀ ∈ H.filter (G.Adj x₁)
                  · rw [card_erase_of_mem h]; omega
                  · rw [erase_eq_of_notMem h]; omega
                have h2 : ((H.filter (G.Adj x₁)).erase x₀).card ≤ (((H.filter (G.Adj x₁)).erase x₀).erase x₂).card + 1 := by
                  by_cases h : x₂ ∈ (H.filter (G.Adj x₁)).erase x₀
                  · rw [card_erase_of_mem h]; omega
                  · rw [erase_eq_of_notMem h]; omega
                omega
              obtain ⟨z, hz⟩ := hz_ex
              have hzx2 : z ≠ x₂ := (mem_erase.mp hz).1
              have hzx0 : z ≠ x₀ := (mem_erase.mp (mem_erase.mp hz).2).1
              rcases mem_filter.mp (mem_erase.mp (mem_erase.mp hz).2).2 with ⟨hzH, hx1z⟩
              have hzx1 : z ≠ x₁ := fun h => G.loopless.irrefl x₁ (h ▸ hx1z)
              have hz_not_P : z ∉ P := by
                intro hzP
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hzP
                have hk0 : k ≠ 0 := fun h => hzx0 (by subst h; rfl)
                have hk1 : k ≠ 1 := fun h => hzx1 (by subst h; rfl)
                have hk2 : k ≠ 2 := fun h => hzx2 (by subst h; rfl)
                exact hHcyc ⟨(P.drop 1).take (k - 1 + 1),
                  walk_sub_cycle hPW (by omega) hk hx1z.symm,
                  fun u hu => hPH u (List.mem_of_mem_drop (List.mem_of_mem_take hu))⟩
              have hz_leaf : (H.filter (G.Adj z)).card ≤ 1 := by
                by_contra hgt
                have hx1_mem : x₁ ∈ H.filter (G.Adj z) := mem_filter.mpr ⟨hx1H, hx1z.symm⟩
                obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hx1_mem]; omega :
                  0 < ((H.filter (G.Adj z)).erase x₁).card)
                have hwx1 : w ≠ x₁ := (mem_erase.mp hw).1
                rcases mem_filter.mp (mem_erase.mp hw).2 with ⟨hwH, hzw⟩
                by_cases hwP : w ∈ P
                · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwP
                  by_cases hk0 : k = 0
                  · have hwx0 : P[k] = x₀ := by subst hk0; rfl
                    rw [hwx0] at hzw
                    exact hHcyc ⟨[x₁, x₀, z],
                      isCycle_three hx01.symm hzx1.symm hzx0.symm
                        (hPW.adj 0 (by omega)).symm hzw.symm hx1z.symm,
                      fun u hu => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl | rfl | rfl <;> assumption⟩
                  · have hk1 : k ≠ 1 := fun h => hwx1 (by subst h; rfl)
                    have hk2 : 2 ≤ k := by omega
                    let Q := z :: (P.drop 1).take k
                    have hQlen : Q.length = k + 1 := by
                      simp only [Q, List.length_cons, List.length_take, List.length_drop]; omega
                    have hQnd : Q.Nodup := List.nodup_cons.mpr ⟨fun hmem =>
                        hz_not_P (List.mem_of_mem_drop (List.mem_of_mem_take hmem)),
                      hPW.nodup.drop.take⟩
                    have hQcyc : IsCycle G Q := by
                      refine ⟨by omega, hQnd, fun i hi => ?_⟩
                      rw [hQlen] at hi
                      rw [List.get_eq_getElem]; dsimp only
                      simp only [hQlen]
                      cases i with
                      | zero =>
                        have hmod1 : (0 + 1) % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
                        simp only [hmod1, Q, List.getElem_cons_zero, List.getElem_cons_succ,
                          List.getElem_take, List.getElem_drop, Nat.add_zero]
                        exact hx1z.symm
                      | succ j =>
                        by_cases hj1 : j + 1 < k
                        · have hj2 : j + 1 + 1 < k + 1 := by omega
                          simp only [Nat.mod_eq_of_lt hj2, Q, List.getElem_cons_succ,
                            List.getElem_take, List.getElem_drop]
                          simpa [Nat.add_assoc] using hPW.adj (1 + j) (by omega)
                        · have hjk : j = k - 1 := by omega
                          have hmod0 : (j + 1 + 1) % (k + 1) = 0 := by
                            rw [show j + 1 + 1 = k + 1 by omega, Nat.mod_self]
                          simp only [hmod0, Q, List.getElem_cons_zero, List.getElem_cons_succ,
                            List.getElem_take, List.getElem_drop]
                          have h1j : 1 + j = k := by omega
                          simpa [h1j] using hzw.symm
                    exact hHcyc ⟨Q, hQcyc, fun u hu => by
                      simp only [Q, List.mem_cons] at hu
                      rcases hu with rfl | hu
                      · exact hzH
                      · exact hPH u (List.mem_of_mem_drop (List.mem_of_mem_take hu))⟩
                · have hwz : w ≠ z := fun h => G.loopless.irrefl z (h ▸ hzw)
                  let Q := w :: z :: P.drop 1
                  have hQnd : Q.Nodup := List.nodup_cons.mpr ⟨fun hm => by
                      simp only [List.mem_cons] at hm
                      rcases hm with rfl | hm
                      · exact hwz rfl
                      · exact hwP (List.mem_of_mem_drop hm),
                    List.nodup_cons.mpr ⟨fun hm => hz_not_P (List.mem_of_mem_drop hm), hPW.nodup.drop⟩⟩
                  have hQadj : ∀ i : ℕ, (hi : i + 1 < Q.length) → G.Adj Q[i] Q[i + 1] := fun i hi => by
                    cases i with
                    | zero => exact hzw.symm
                    | succ j =>
                      cases j with
                      | zero => simpa [Q, x₁] using hx1z.symm
                      | succ m =>
                        simp only [Q, List.getElem_cons_succ, List.getElem_drop]
                        simpa [Nat.add_assoc] using hPW.adj (1 + m) (by
                          simp only [Q, List.length_cons, List.length_drop] at hi; omega)
                  have hle := hPmax Q (fun u hu => by
                    simp only [Q, List.mem_cons] at hu
                    rcases hu with rfl | rfl | hu
                    · exact hwH
                    · exact hzH
                    · exact hPH u (List.mem_of_mem_drop hu)) ⟨hQnd, hQadj⟩
                  simp only [Q, List.length_cons, List.length_drop] at hle; omega
              obtain ⟨hza, hzb, hzc⟩ := hleaf_abc z hzH hz_leaf
              have hz_ne_xr : z ≠ xr := fun h => hz_not_P (h ▸ List.getElem_mem _)
              have hza_ne : z ≠ a := fun h => (mem_sdiff.mp hzH).2 (h ▸ hVC_eq ▸ by simp)
              have hx1a_ne : x₁ ≠ a := hdisj_33 x₁ (by simp) a (by simp)
              have hx0a_ne : x₀ ≠ a := hdisj_33 x₀ (by simp) a (by simp)
              have hC4 := isCycle_four hx01.symm hx1a_ne hzx1.symm hx0a_ne hzx0.symm hza_ne.symm
                (hPW.adj 0 (by omega)).symm hx0a hza.symm hx1z.symm
              have hC3' := isCycle_three (hdisj_33 xr (by simp) b (by simp))
                (hdisj_33 xr (by simp) c (by simp)) hbc hxrb hadj_bc hxrc.symm
              refine two_cycles_of_list_pair hC4 hC3' ?_
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                mem_insert, mem_singleton] at hu1 hu2
              rcases hu1 with h1 | h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2
              · exact hx1r (h1.symm.trans h2)
              · exact hdisj_33 x₁ (by simp) b (by simp) (h1.symm.trans h2)
              · exact hdisj_33 x₁ (by simp) c (by simp) (h1.symm.trans h2)
              · exact hx0r (h1.symm.trans h2)
              · exact hdisj_33 x₀ (by simp) b (by simp) (h1.symm.trans h2)
              · exact hdisj_33 x₀ (by simp) c (by simp) (h1.symm.trans h2)
              · exact (hdisj_33 xr (by simp) a (by simp)).symm (h1.symm.trans h2)
              · exact hab (h1.symm.trans h2)
              · exact hac (h1.symm.trans h2)
              · exact hz_ne_xr (h1.symm.trans h2)
              · exact (mem_sdiff.mp hzH).2 ((h1.symm.trans h2) ▸ hVC_eq ▸ by simp)
              · exact (mem_sdiff.mp hzH).2 ((h1.symm.trans h2) ▸ hVC_eq ▸ by simp)
      · -- P.length = 2
        have hP2eq : P.length = 2 := by omega
        have hHdiff : (H \ {x₀, x₁}).Nonempty := by
          refine card_pos.mp ?_
          have hle2 : ({x₀, x₁} : Finset (Fin n)).card ≤ 2 :=
            (card_insert_le _ _).trans (by simp)
          have h1 := card_sdiff_add_card_inter H {x₀, x₁}
          have h2 : (H ∩ {x₀, x₁}).card ≤ ({x₀, x₁} : Finset (Fin n)).card :=
            card_le_card inter_subset_right
          omega
        obtain ⟨y₀, hy₀⟩ := hHdiff
        rcases mem_sdiff.mp hy₀ with ⟨hy0H, hy0_not⟩
        simp only [mem_insert, mem_singleton, not_or] at hy0_not
        obtain ⟨hy0x0, hy0x1⟩ := hy0_not
        obtain ⟨y₁, hy₁⟩ := card_pos.mp (hdeg_H1 y₀ hy0H)
        rcases mem_filter.mp hy₁ with ⟨hy1H, hy01⟩
        have hy01_ne : y₀ ≠ y₁ := fun h => G.loopless.irrefl y₀ (h ▸ hy01)
        have hx0_only : ∀ w ∈ H, G.Adj x₀ w → w = x₁ := fun w hwH hadj => by
          by_contra hne
          have hle : ({x₁, w} : Finset (Fin n)).card ≤ (H.filter (G.Adj x₀)).card := by
            refine card_le_card fun u hu => ?_
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact mem_filter.mpr ⟨hx1H, hPW.adj 0 (by omega)⟩
            · exact mem_filter.mpr ⟨hwH, hadj⟩
          rw [card_pair (Ne.symm hne)] at hle; omega
        have hx1_only : ∀ w ∈ H, G.Adj x₁ w → w = x₀ := fun w hwH hadj => by
          have hx1_leaf : (H.filter (G.Adj x₁)).card ≤ 1 := by
            have : xr = x₁ := by dsimp [xr, x₁]; congr 1; omega
            rwa [← this]
          by_contra hne
          have hle : ({x₀, w} : Finset (Fin n)).card ≤ (H.filter (G.Adj x₁)).card := by
            refine card_le_card fun u hu => ?_
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact mem_filter.mpr ⟨hx0H, (hPW.adj 0 (by omega)).symm⟩
            · exact mem_filter.mpr ⟨hwH, hadj⟩
          rw [card_pair (Ne.symm hne)] at hle; omega
        have hy1x0 : y₁ ≠ x₀ := fun h => hy0x1 (hx0_only y₀ hy0H (h ▸ hy01.symm))
        have hy1x1 : y₁ ≠ x₁ := fun h => hy0x0 (hx1_only y₀ hy0H (h ▸ hy01.symm))
        have hy0_leaf : (H.filter (G.Adj y₀)).card ≤ 1 := by
          by_contra hgt
          have hy1_mem : y₁ ∈ H.filter (G.Adj y₀) := mem_filter.mpr ⟨hy1H, hy01⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hy1_mem]; omega :
            0 < ((H.filter (G.Adj y₀)).erase y₁).card)
          have hwy1 : w ≠ y₁ := (mem_erase.mp hw).1
          rcases mem_filter.mp (mem_erase.mp hw).2 with ⟨hwH, hy0w⟩
          have hwy0 : w ≠ y₀ := fun h => G.loopless.irrefl y₀ (h ▸ hy0w)
          let Q := [w, y₀, y₁]
          have hle := hPmax Q (fun u hu => by
            simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> assumption)
            ⟨by simp [Q, hwy0, hwy1, hy01_ne], fun i hi => by
              simp only [Q, List.length_cons, List.length_nil] at hi
              have hi' : i < 2 := by omega
              interval_cases i
              · exact hy0w.symm
              · exact hy01⟩
          simp only [Q, List.length_cons, List.length_nil, hP2eq] at hle; omega
        have hy1_leaf : (H.filter (G.Adj y₁)).card ≤ 1 := by
          by_contra hgt
          have hy0_mem : y₀ ∈ H.filter (G.Adj y₁) := mem_filter.mpr ⟨hy0H, hy01.symm⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hy0_mem]; omega :
            0 < ((H.filter (G.Adj y₁)).erase y₀).card)
          have hwy0 : w ≠ y₀ := (mem_erase.mp hw).1
          rcases mem_filter.mp (mem_erase.mp hw).2 with ⟨hwH, hy1w⟩
          have hwy1 : w ≠ y₁ := fun h => G.loopless.irrefl y₁ (h ▸ hy1w)
          let Q := [y₀, y₁, w]
          have hle := hPmax Q (fun u hu => by
            simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> assumption)
            ⟨by simp [Q, hy01_ne, hwy0.symm, hwy1.symm], fun i hi => by
              simp only [Q, List.length_cons, List.length_nil] at hi
              have hi' : i < 2 := by omega
              interval_cases i
              · exact hy01
              · exact hy1w⟩
          simp only [Q, List.length_cons, List.length_nil, hP2eq] at hle; omega
        obtain ⟨hy0a, hy0b, hy0c⟩ := hleaf_abc y₀ hy0H hy0_leaf
        obtain ⟨hy1a, hy1b, hy1c⟩ := hleaf_abc y₁ hy1H hy1_leaf
        have hdisj_all : ∀ u ∈ ({x₀, x₁, y₀, y₁} : Finset (Fin n)),
            ∀ v ∈ ({a, b} : Finset (Fin n)), u ≠ v := fun u hu v hv heq => by
          subst heq
          have huH : u ∈ H := by
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl <;> assumption
          have huV : u ∈ VC := by
            rw [hVC_eq]; simp only [mem_insert, mem_singleton] at hv ⊢; tauto
          exact (mem_sdiff.mp huH).2 huV
        have hC1 := isCycle_three hx01 (hdisj_all x₀ (by simp) a (by simp))
          (hdisj_all x₁ (by simp) a (by simp)) (hPW.adj 0 (by omega)) (hleaf_abc x₁ hx1H (by
            have : xr = x₁ := by dsimp [xr, x₁]; congr 1; omega
            rwa [← this])).1 hx0a.symm
        have hC2 := isCycle_three hy01_ne (hdisj_all y₀ (by simp) b (by simp))
          (hdisj_all y₁ (by simp) b (by simp)) hy01 hy1b hy0b.symm
        refine two_cycles_of_list_pair hC1 hC2 ?_
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          mem_insert, mem_singleton] at hu1 hu2
        rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2
        · exact hy0x0 (h2.symm.trans h1)
        · exact hy1x0.symm (h1.symm.trans h2)
        · exact hdisj_all x₀ (by simp) b (by simp) (h1.symm.trans h2)
        · exact hy0x1 (h2.symm.trans h1)
        · exact hy1x1.symm (h1.symm.trans h2)
        · exact hdisj_all x₁ (by simp) b (by simp) (h1.symm.trans h2)
        · exact (hdisj_all y₀ (by simp) a (by simp)).symm (h1.symm.trans h2)
        · exact (hdisj_all y₁ (by simp) a (by simp)).symm (h1.symm.trans h2)
        · exact hab (h1.symm.trans h2)