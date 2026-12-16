-- Prove2me | solution 1 for KarpovKarabekyan2026.families_a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:12:13.625615+00:00
-- url     : https://prove2.me/submissions/92597e9d-78af-4f46-b605-b7561cd4c748

import Theorems.hex_23.hex_1c.Thm_KarpovKarabekyan2026_thermostat_lemma
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKFamiliesAux

open KarpovKarabekyan2026

/-- The levels `0, …, r` of `Fin T`, as an embedding of `Fin (r + 1)`. -/
def emb {T : ℕ} (r : Fin T) : Fin (r.val + 1) ↪ Fin T :=
  ⟨fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 r.2⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

lemma emb_val {T : ℕ} (r : Fin T) (j : Fin (r.val + 1)) : (emb r j).val = j.val := rfl

lemma sum_lift {T : ℕ} (r : Fin T) (P : Fin T → Prop) [DecidablePred P]
    (hP : ∀ i, P i → i ≤ r) (f : Fin T → ℕ) :
    ∑ i ∈ univ.filter P, f i = ∑ j ∈ univ.filter (fun j => P (emb r j)), f (emb r j) := by
  rw [← Finset.sum_map _ (emb r) f]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · intro hi
    have hle : i.val < r.val + 1 := Nat.lt_succ_of_le (hP i hi)
    have e : emb r ⟨i.val, hle⟩ = i := Fin.ext rfl
    exact ⟨⟨i.val, hle⟩, by rw [e]; exact hi, e⟩
  · rintro ⟨j, hj, rfl⟩
    exact hj

/-- Peeling the level `k + 1` off `B_{>k}`. -/
lemma sumBAbove_succ {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) (k k1 : Fin T)
    (hk1 : k1.val = k.val + 1) :
    sumBAbove m c k = sumBAbove m c k1 + (if c k1 = false then m k1 else 0) := by
  unfold sumBAbove
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ i : Fin T, (if k < i ∧ c i = false then m i else 0) =
      (if k1 < i ∧ c i = false then m i else 0) +
        (if k1 = i then (if c k1 = false then m k1 else 0) else 0) := by
    intro i
    by_cases hi : k1 = i
    · subst hi
      have h1 : k < k1 := by rw [Fin.lt_def]; omega
      simp [h1]
    · have h2 : (k < i) ↔ (k1 < i) := by
        rw [Fin.lt_def, Fin.lt_def]
        have : k1.val ≠ i.val := fun h => hi (Fin.ext h)
        omega
      simp [h2, hi]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

end KKFamiliesAux

open KarpovKarabekyan2026 KKFamiliesAux in
theorem solution (T u : ℕ) (m : Fin T → ℕ) (hpos : ∀ k, 0 < m k) (heven : ∀ k, Even (m k))
    (hsum : ∑ k, m k = 4 * u) (r : Fin T)
    (hr : u ≤ ∑ i ∈ univ.filter (fun i : Fin T => i ≤ r), m i) :
    ∃ c : Fin T → Bool, IsValidColouring m u c ∧ c r = true ∧ ∀ k, r < k → c k = false := by
  let m' : Fin (r.val + 1) → ℕ := fun j => m (emb r j)
  have hMr : ∑ i ∈ univ.filter (fun i : Fin T => i ≤ r), m i = ∑ j, m' j := by
    rw [sum_lift r _ (fun i h => h)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    have := j.2
    simp only [mem_filter, mem_univ, true_and, iff_true, Fin.le_iff_val_le_val, emb_val]
    omega
  set R := ∑ i ∈ univ.filter (fun i : Fin T => r < i), m i with hRdef
  have hsplit : ∑ i ∈ univ.filter (fun i : Fin T => i ≤ r), m i + R = 4 * u := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin T => i ≤ r)]
    simp [hRdef, not_le]
  set Mr := ∑ j, m' j with hMrdef
  have hMr_pos : m' (Fin.last r.val) ≤ Mr :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hlastpos : 0 < m' (Fin.last r.val) := hpos _
  have he : Mr - u < Mr := by omega
  obtain ⟨c', ⟨hconf, hlast⟩, -⟩ :=
    thermostat_lemma r.val m' (fun k => hpos _) (Mr - u) he true
  let c : Fin T → Bool := fun i => if h : i ≤ r then c' ⟨i.val, Nat.lt_succ_of_le h⟩ else false
  have hc_emb : ∀ j, c (emb r j) = c' j := by
    intro j
    simp only [c]
    rw [dif_pos (show emb r j ≤ r from Nat.le_of_lt_succ j.2)]
    rfl
  have hc_out : ∀ i, ¬ i ≤ r → c i = false := fun i hi => by simp only [c]; rw [dif_neg hi]
  -- transfer of the two partial sums to the truncated sequence
  have hA : ∀ k (hk : k ≤ r),
      sumABelow m c k = sumABelow m' c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    unfold sumABelow
    rw [sum_lift r _ (fun i h => le_of_lt (lt_of_lt_of_le h.1 hk))]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_univ, true_and, hc_emb, Fin.lt_def, emb_val]
  have hB : ∀ k (hk : k ≤ r),
      sumBAbove m c k = sumBAbove m' c' ⟨k.val, Nat.lt_succ_of_le hk⟩ + R := by
    intro k hk
    unfold sumBAbove
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin T => i ≤ r), filter_filter,
      filter_filter, sum_lift r _ (fun i h => h.2)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      have := j.2
      have hj : (j : ℕ) ≤ (r : ℕ) := Nat.le_of_lt_succ j.2
      simp only [mem_filter, mem_univ, true_and, hc_emb, Fin.lt_def,
        Fin.le_iff_val_le_val, emb_val, hj, and_true]
    · rw [hRdef]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [mem_filter, mem_univ, true_and, not_le]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h
        exact ⟨⟨lt_of_le_of_lt hk h, hc_out i (not_le.mpr h)⟩, h⟩
  have h3u : Mr - u + R = 3 * u := by omega
  -- the configuration conditions, read on `Fin T`
  have cA : ∀ k (hk : k ≤ r), c k = true → sumABelow m c k + sumBAbove m c k ≤ 3 * u := by
    intro k hk hck
    have := (hconf ⟨k.val, Nat.lt_succ_of_le hk⟩).1
    have e1 : c k = c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
      rw [← hc_emb]; rfl
    rw [hA k hk, hB k hk]
    have := this (e1 ▸ hck)
    omega
  have cB : ∀ k (hk : k ≤ r), c k = false →
      3 * u < sumABelow m c k + sumBAbove m c k + m k := by
    intro k hk hck
    have := (hconf ⟨k.val, Nat.lt_succ_of_le hk⟩).2
    have e1 : c k = c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
      rw [← hc_emb]; rfl
    rw [hA k hk, hB k hk]
    have := this (e1 ▸ hck)
    have hm : m' ⟨k.val, Nat.lt_succ_of_le hk⟩ = m k := rfl
    omega
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k hk
    have hsucc := sumBAbove_succ m c ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    constructor
    · intro ha hb
      have hle : (⟨k, by omega⟩ : Fin T) ≤ r := by
        by_contra hn; rw [hc_out _ hn] at ha; exact absurd ha (by decide)
      have := cA _ hle ha
      rw [hsucc, if_pos hb] at this
      have := hpos ⟨k + 1, hk⟩
      omega
    · intro ha hb
      have hle1 : (⟨k + 1, hk⟩ : Fin T) ≤ r := by
        by_contra hn; rw [hc_out _ hn] at hb; exact absurd hb (by decide)
      have hle : (⟨k, by omega⟩ : Fin T) ≤ r := by
        rw [Fin.le_iff_val_le_val] at hle1 ⊢; simp at hle1 ⊢; omega
      have := cB _ hle ha
      rw [hsucc, if_neg (by rw [hb]; decide)] at this
      omega
  · simp only [c]
    rw [dif_pos le_rfl]
    have hl : (⟨r.val, Nat.lt_succ_of_le le_rfl⟩ : Fin (r.val + 1)) = Fin.last r.val :=
      Fin.ext rfl
    rw [hl]; exact hlast
  · intro k hk
    exact hc_out k (not_le.mpr hk)
