-- Prove2me | solution 1 for WangZeng2026.extend_two
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:32:21.917252+00:00
-- url     : https://prove2.me/submissions/a342b5d5-4c42-4468-b655-4623ff93652d

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace WangZeng2026

section helpers
variable {V : Type*} (D : V → V → Prop) [DecidableRel D]

theorem outIn_mono {S T : Finset V} (h : S ⊆ T) (v : V) : outIn D v S ≤ outIn D v T :=
  card_le_card (filter_subset_filter _ h)

theorem outIn_split [Fintype V] [DecidableEq V] (v : V) (A : Finset V) :
    outIn D v univ = outIn D v A + outIn D v (univ \ A) := by
  unfold outIn
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
    union_sdiff_of_subset (subset_univ A)]

theorem outIn_le_card (v : V) (A : Finset V) : outIn D v A ≤ A.card :=
  card_le_card (filter_subset _ _)

theorem minOutGE_mono {S : Finset V} {d e : ℕ} (h : MinOutGE D S d) (hed : e ≤ d) :
    MinOutGE D S e := fun v hv => hed.trans (h v hv)

end helpers

theorem closed_complement {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (k d : ℕ) (A : Finset V) (hA : ∀ u ∉ A, outIn D u A ≤ k)
    (hd : MinOutGE D univ d) : MinOutGE D (univ \ A) (d - k) := by
  intro v hv
  have h1 := hd v (mem_univ v)
  have h2 := hA v (mem_sdiff.mp hv).2
  have h3 := outIn_split D v A
  omega

theorem extend_two_arch {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (d₁ d₂ : ℕ) (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) (hd : MinOutGE D univ (d₁ + d₂ - 1))
    (U₁ U₂ : Finset V) (hdisj : Disjoint U₁ U₂) (hU₁ : MinOutGE D U₁ d₁)
    (hU₂ : MinOutGE D U₂ d₂) :
    ∃ R : Finset V, U₁ ⊆ R ∧ Disjoint R U₂ ∧ MinOutGE D R d₁ ∧ MinOutGE D (univ \ R) d₂ := by
  classical
  set C := (univ : Finset V).powerset.filter
    (fun S => U₁ ⊆ S ∧ Disjoint S U₂ ∧ MinOutGE D S d₁) with hC
  have hU : U₁ ∈ C := by
    rw [hC, mem_filter]; exact ⟨mem_powerset.mpr (subset_univ _), subset_rfl, hdisj, hU₁⟩
  obtain ⟨R, hRC, hmax⟩ := exists_max_image C card ⟨U₁, hU⟩
  rw [hC, mem_filter] at hRC
  obtain ⟨_, hUR, hRU, hR⟩ := hRC
  refine ⟨R, hUR, hRU, hR, fun v hv => ?_⟩
  have hvR : v ∉ R := (mem_sdiff.mp hv).2
  by_cases hv2 : v ∈ U₂
  · exact (hU₂ v hv2).trans (outIn_mono D (fun w hw => mem_sdiff.mpr
      ⟨mem_univ w, fun hwR => disjoint_left.mp hRU hwR hw⟩) v)
  · have hlt : outIn D v R < d₁ := by
      by_contra hge
      push Not at hge
      have hins : insert v R ∈ C := by
        rw [hC, mem_filter]
        refine ⟨mem_powerset.mpr (subset_univ _), hUR.trans (subset_insert _ _), ?_, ?_⟩
        · exact disjoint_insert_left.mpr ⟨hv2, hRU⟩
        · intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact hge.trans (outIn_mono D (subset_insert _ _) _)
          · exact (hR w hw).trans (outIn_mono D (subset_insert _ _) _)
      have := hmax _ hins
      rw [card_insert_of_notMem hvR] at this
      omega
    have h1 := hd v (mem_univ v)
    have h3 := outIn_split D v R
    omega

theorem girth_upper {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (k g : ℕ) (hk : 1 ≤ k) (f : Fin g → V) (hf : IsCycle D g f)
    (hd : MinOutGE D univ (k + g)) : HasPartition D k 1 := by
  obtain ⟨hg, hinj, harc⟩ := hf
  set Z : Finset V := univ.image f with hZ
  have hZc : Z.card ≤ g := by
    rw [hZ]; exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  set H : Finset V := univ \ Z with hH
  have hHk : MinOutGE D H k := by
    intro v _
    rw [hH]
    have h1 := hd v (mem_univ v)
    have h3 := outIn_split D v Z
    have h4 := outIn_le_card D v Z
    omega
  have hZ1 : MinOutGE D Z 1 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨f (finRotate g i), mem_filter.mpr
      ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, harc i⟩⟩
  have i0 : Fin g := ⟨0, by omega⟩
  have hHne : H.Nonempty := by
    have h1 := hd (f i0) (mem_univ _)
    unfold outIn at h1
    obtain ⟨w, hw, hwZ⟩ := exists_mem_notMem_of_card_lt_card (s := Z)
      (t := univ.filter (fun w => D (f i0) w)) (by omega)
    exact ⟨w, mem_sdiff.mpr ⟨mem_univ _, hwZ⟩⟩
  obtain ⟨R, hHR, hRZ, hR, hB⟩ := extend_two_arch D k 1 hk le_rfl
    (minOutGE_mono D hd (by omega)) H Z disjoint_sdiff_self_left hHk hZ1
  refine ⟨R, hHne.mono hHR, ⟨f i0, mem_sdiff.mpr ⟨mem_univ _, fun h =>
    disjoint_left.mp hRZ h (mem_image.mpr ⟨i0, mem_univ _, rfl⟩)⟩⟩, hR, hB⟩

/-- A nonempty set in which every vertex has an out-neighbour contains a cycle. -/
theorem exists_cycle_in {V : Type*} [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (hl : Loopless D) (S : Finset V) (hS : S.Nonempty) (h : MinOutGE D S 1) :
    ∃ (g : ℕ) (f : Fin g → V), IsCycle D g f ∧ ∀ i, f i ∈ S := by
  classical
  have hn : ∀ v : S, ∃ w : S, D v w := by
    intro v
    obtain ⟨w, hw⟩ := card_pos.mp (h v v.2)
    exact ⟨⟨w, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩
  choose nxt hnxt using hn
  obtain ⟨s0, hs0⟩ := hS
  let seq : ℕ → S := fun n => nxt^[n] ⟨s0, hs0⟩
  have hseq : ∀ n, seq (n + 1) = nxt (seq n) := fun n =>
    Function.iterate_succ_apply' nxt n _
  have hex : ∃ j, ∃ i < j, seq i = seq j := by
    obtain ⟨x, y, hxy, he⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨y, x, hlt, he⟩
    · exact ⟨x, y, hlt, he.symm⟩
  obtain ⟨i0, hi0, heq⟩ := Nat.find_spec hex
  set j0 := Nat.find hex with hj0
  have hmin : ∀ a b, a < b → b < j0 → seq a ≠ seq b := by
    intro a b hab hb he
    have := Nat.find_min' hex ⟨a, hab, he⟩
    omega
  have hg2 : 2 ≤ j0 - i0 := by
    by_contra hlt
    have h1 : j0 = i0 + 1 := by omega
    rw [h1, hseq] at heq
    have hx := hnxt (seq i0)
    rw [← heq] at hx
    exact hl _ hx
  obtain ⟨m, hm⟩ : ∃ m, j0 - i0 = m + 1 := ⟨j0 - i0 - 1, by omega⟩
  refine ⟨m + 1, fun t => (seq (i0 + t)).1, ⟨by omega, ?_, ?_⟩, fun t => (seq (i0 + t)).2⟩
  · intro a b hab
    simp only at hab
    have hab' : seq (i0 + a) = seq (i0 + b) := Subtype.ext hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hmin _ _ (by omega) (by omega) hab'
    · exact hmin _ _ (by omega) (by omega) hab'.symm
  · intro t
    simp only
    have hD := hnxt (seq (i0 + t))
    rw [← hseq] at hD
    rw [coe_finRotate]
    split_ifs with ht
    · have : i0 + t + 1 = j0 := by rw [ht, Fin.val_last]; omega
      rw [this, ← heq] at hD
      simpa using hD
    · exact hD

theorem criterion {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (k : ℕ) (hk : 1 ≤ k) (hl : Loopless D) (hd : MinOutGE D univ k) :
    HasPartition D k 1 ↔ ∃ (g : ℕ) (f : Fin g → V) (H : Finset V),
      IsCycle D g f ∧ H.Nonempty ∧ MinOutGE D H k ∧ ∀ i, f i ∉ H := by
  constructor
  · rintro ⟨R, hR, hB, hRk, hB1⟩
    obtain ⟨g, f, hf, hfB⟩ := exists_cycle_in D hl _ hB hB1
    exact ⟨g, f, R, hf, hR, hRk, fun i hi => (mem_sdiff.mp (hfB i)).2 hi⟩
  · rintro ⟨g, f, H, ⟨hg, hinj, harc⟩, hH, hHk, hfH⟩
    set Z : Finset V := univ.image f with hZ
    have hZ1 : MinOutGE D Z 1 := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact card_pos.mpr ⟨f (finRotate g i), mem_filter.mpr
        ⟨mem_image.mpr ⟨_, mem_univ _, rfl⟩, harc i⟩⟩
    have hdisj : Disjoint H Z := by
      rw [disjoint_left]
      intro v hv hvZ
      obtain ⟨i, _, rfl⟩ := mem_image.mp hvZ
      exact hfH i hv
    have i0 : Fin g := ⟨0, by omega⟩
    obtain ⟨R, hHR, hRZ, hR, hB⟩ := extend_two_arch D k 1 hk le_rfl
      (minOutGE_mono D hd (by omega)) H Z hdisj hHk hZ1
    exact ⟨R, hH.mono hHR, ⟨f i0, mem_sdiff.mpr ⟨mem_univ _, fun h =>
      disjoint_left.mp hRZ h (mem_image.mpr ⟨i0, mem_univ _, rfl⟩)⟩⟩, hR, hB⟩


/-- In a loopless digraph with no pair of opposite arcs, a nonempty vertex set `S` with
`δ⁺(D[S]) ≥ d` has at least `2d + 1` vertices (count the arcs inside `S`). -/
theorem card_ge_of_antisymm {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (hl : Loopless D) (ha : ∀ x y, D x y → ¬ D y x) (S : Finset V)
    (hS : S.Nonempty) (d : ℕ) (hd : MinOutGE D S d) : 2 * d + 1 ≤ S.card := by
  have hsum : S.card * d ≤ ∑ v ∈ S, ∑ w ∈ S, (if D v w then 1 else 0 : ℕ) := by
    have h := Finset.card_nsmul_le_sum S (fun v => outIn D v S) d hd
    rw [smul_eq_mul] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl (fun v _ => ?_)))
    rw [outIn, Finset.card_filter]
  have hpt : ∀ v ∈ S, ∀ w ∈ S, (if D v w then 1 else 0 : ℕ) + (if D w v then 1 else 0) ≤
      (if v ≠ w then 1 else 0) := by
    intro v _ w _
    by_cases hvw : v = w
    · subst hvw; simp [hl v]
    · by_cases h1 : D v w
      · have h2 := ha v w h1; simp [h1, h2, hvw]
      · by_cases h2 : D w v <;> simp [h1, h2, hvw]
  have hne : ∀ v ∈ S, ∑ w ∈ S, (if v ≠ w then 1 else 0 : ℕ) = S.card - 1 := by
    intro v hv
    rw [← Finset.card_filter, Finset.filter_ne, Finset.card_erase_of_mem hv]
  have h2 : 2 * ∑ v ∈ S, ∑ w ∈ S, (if D v w then 1 else 0 : ℕ) ≤ S.card * (S.card - 1) := by
    calc 2 * ∑ v ∈ S, ∑ w ∈ S, (if D v w then 1 else 0 : ℕ)
        = ∑ v ∈ S, ∑ w ∈ S, ((if D v w then 1 else 0 : ℕ) + (if D w v then 1 else 0)) := by
          rw [two_mul]
          conv_rhs => rw [Finset.sum_congr rfl (fun v _ => Finset.sum_add_distrib),
            Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_comm
      _ ≤ ∑ v ∈ S, ∑ w ∈ S, (if v ≠ w then 1 else 0 : ℕ) :=
          Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun w hw => hpt v hv w hw))
      _ = ∑ v ∈ S, (S.card - 1) := Finset.sum_congr rfl hne
      _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hpos : 0 < S.card := hS.card_pos
  have h3 : S.card * (2 * d) ≤ S.card * (S.card - 1) := by nlinarith
  have h4 := Nat.le_of_mul_le_mul_left h3 hpos
  omega

theorem tournament_spec (k : ℕ) :
    Loopless (tournament k) ∧ (∀ x y, tournament k x y → ¬ tournament k y x) ∧
      ∀ x, outIn (tournament k) x univ = k + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [tournament]
  · intro x y hxy hyx
    simp only [tournament, Finset.mem_Icc] at hxy hyx
    have hneg : x - y = -(y - x) := by abel
    rw [hneg, Fin.val_neg] at hyx
    have hlt := (y - x).isLt
    split_ifs at hyx with h0
    · rw [h0] at hxy; simp at hxy
    · omega
  · intro x
    unfold outIn
    have h1 : (univ.filter (fun w => tournament k x w)).card =
        (univ.filter (fun a : Fin (2 * k + 3) => a.val ∈ Icc 1 (k + 1))).card := by
      apply Finset.card_bij (fun y _ => y - x)
      · intro y hy
        simpa [tournament] using hy
      · intro y₁ _ y₂ _ h
        simpa using h
      · intro a ha
        refine ⟨a + x, ?_, ?_⟩
        · simpa [tournament] using ha
        · simp
    rw [h1]
    have h2 : (univ.filter (fun a : Fin (2 * k + 3) => a.val ∈ Icc 1 (k + 1))).card =
        (Icc 1 (k + 1)).card := by
      apply Finset.card_bij (fun a _ => a.val)
      · intro a ha
        simpa using ha
      · intro a₁ _ a₂ _ h
        exact Fin.ext h
      · intro b hb
        have hb' := Finset.mem_Icc.mp hb
        exact ⟨⟨b, by omega⟩, by simpa using hb, rfl⟩
    rw [h2, Nat.card_Icc]
    omega

theorem tournament_no_partition (k : ℕ) : ¬ HasPartition (tournament k) k 1 := by
  rintro ⟨R, hR, hB, hRd, hBd⟩
  obtain ⟨hl, ha, _⟩ := tournament_spec k
  have h1 := card_ge_of_antisymm (tournament k) hl ha R hR k hRd
  have h2 := card_ge_of_antisymm (tournament k) hl ha (univ \ R) hB 1 hBd
  have h3 : (univ \ R).card = 2 * k + 3 - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
  have h4 : R.card ≤ 2 * k + 3 := by
    simpa using Finset.card_le_univ R
  omega

theorem F21_lower : ∃ (n : ℕ) (D : Fin n → Fin n → Prop) (_ : DecidableRel D),
    0 < n ∧ Loopless D ∧ MinOutGE D univ 3 ∧ ¬ HasPartition D 2 1 := by
  obtain ⟨hl, _, hout⟩ := tournament_spec 2
  refine ⟨2 * 2 + 3, tournament 2, inferInstance, by norm_num, hl, ?_, tournament_no_partition 2⟩
  intro v _
  rw [hout v]

end WangZeng2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open WangZeng2026 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (d₁ d₂ : ℕ) (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) (hd : MinOutGE D univ (d₁ + d₂ - 1))
    (U₁ U₂ : Finset V) (hdisj : Disjoint U₁ U₂) (hU₁ : MinOutGE D U₁ d₁)
    (hU₂ : MinOutGE D U₂ d₂) :
    ∃ R : Finset V, U₁ ⊆ R ∧ Disjoint R U₂ ∧ MinOutGE D R d₁ ∧ MinOutGE D (univ \ R) d₂ := by
  apply WangZeng2026.extend_two_arch <;> assumption
