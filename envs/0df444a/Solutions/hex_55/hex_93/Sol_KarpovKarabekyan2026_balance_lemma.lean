-- Prove2me | solution 1 for KarpovKarabekyan2026.balance_lemma
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T08:19:57.673476+00:00
-- url     : https://prove2.me/submissions/1b68ebdc-b213-47ea-857c-67ad074172d3

import Theorems.hex_23.hex_1c.Thm_KarpovKarabekyan2026_thermostat_lemma
import Theorems.hex_bf.hex_9f.Thm_KarpovKarabekyan2026_families_a
import Theorems.hex_48.hex_8f.Thm_KarpovKarabekyan2026_mirror_symmetry
import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

set_option autoImplicit false

open Finset

namespace KKBalanceAux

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

end KKBalanceAux

open KarpovKarabekyan2026 KKBalanceAux in
theorem solution (T u : ℕ) (m : Fin T → ℕ) (hbasic : IsBasic (List.ofFn m))
    (hsum : ∑ k, m k = 4 * u) (p q : Fin T) (hpq : p < q) (hp : m p % 4 = 2) (hq : m q % 4 = 2) :
    ∃ c : Fin T → Bool, IsValidColouring m u c ∧ c p ≠ c q := by
  have hpos : ∀ k, 0 < m k := fun k => (hbasic.1 (m k) (by simp)).1
  have heven : ∀ k, Even (m k) := fun k => (hbasic.1 (m k) (by simp)).2
  -- Case I: `M_p ≥ u`
  by_cases h1 : u ≤ ∑ i ∈ univ.filter (fun i : Fin T => i ≤ p), m i
  · obtain ⟨c, hv, hcp, hgt⟩ := families_a T u m hpos heven hsum p h1
    exact ⟨c, hv, by rw [hcp, hgt q hpq]; decide⟩
  -- Case II: `m - M_{q-1} ≥ u`, by mirror symmetry
  by_cases h2 : u ≤ ∑ i ∈ univ.filter (fun i : Fin T => q ≤ i), m i
  · let m' : Fin T → ℕ := fun k => m (Fin.rev k)
    have hsum' : ∑ k, m' k = 4 * u := by
      rw [← hsum]; exact Equiv.sum_comp Fin.revPerm m
    have hr' : u ≤ ∑ i ∈ univ.filter (fun i : Fin T => i ≤ Fin.rev q), m' i := by
      refine le_trans h2 (le_of_eq ?_)
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Equiv.sum_comp Fin.revPerm (fun j => if q ≤ j then m j else 0)]
      apply Finset.sum_congr rfl
      intro i _
      have : (q ≤ Fin.rev i) ↔ (i ≤ Fin.rev q) := by
        rw [Fin.le_def, Fin.le_def, Fin.val_rev, Fin.val_rev]; have := i.2; have := q.2; omega
      simp [Fin.revPerm_apply, this, m']
    obtain ⟨c', hv', hcq, hgt⟩ :=
      families_a T u m' (fun k => hpos _) (fun k => heven _) hsum' (Fin.rev q) hr'
    have hmir := mirror_symmetry T u m' c' hv'
    refine ⟨fun k => !c' (Fin.rev k), ?_, ?_⟩
    · simpa [m', Fin.rev_rev] using hmir
    · have := hgt (Fin.rev p) (Fin.rev_lt_rev.mpr hpq)
      simp [hcq, this]
  -- Case III: Lemma 6(b) with `r = q`, then `c p = A`
  have hle_q : ∀ i, (if i ≤ q then m i else 0) + (if q ≤ i then m i else 0) =
      m i + (if i = q then m i else 0) := by
    intro i
    by_cases hi : i = q
    · subst hi; simp
    · rcases lt_or_gt_of_ne hi with h | h
      · simp [h.le, not_le.mpr h, hi]
      · simp [h.le, not_le.mpr h, hi]
  have hsplit : ∑ i ∈ univ.filter (fun i : Fin T => i ≤ q), m i +
      ∑ i ∈ univ.filter (fun i : Fin T => q ≤ i), m i = 4 * u + m q := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i _ => hle_q i), Finset.sum_add_distrib, hsum,
      Finset.sum_ite_eq']
    simp
  have hmq : m q ≤ ∑ i ∈ univ.filter (fun i : Fin T => q ≤ i), m i :=
    Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (by simp)
  let m' : Fin (q.val + 1) → ℕ := fun j => m (emb q j)
  have hMq : ∑ i ∈ univ.filter (fun i : Fin T => i ≤ q), m i = ∑ j, m' j := by
    rw [sum_lift q _ (fun i h => h)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    have := j.2
    simp only [mem_filter, mem_univ, true_and, iff_true, Fin.le_iff_val_le_val, emb_val]
    omega
  have he : 3 * u < ∑ j, m' j := by omega
  obtain ⟨c', ⟨hconf, hlast⟩, -⟩ :=
    thermostat_lemma q.val m' (fun k => hpos _) (3 * u) he false
  let c : Fin T → Bool := fun i => if h : i ≤ q then c' ⟨i.val, Nat.lt_succ_of_le h⟩ else true
  have hc_emb : ∀ j, c (emb q j) = c' j := by
    intro j
    simp only [c]
    rw [dif_pos (show emb q j ≤ q from Nat.le_of_lt_succ j.2)]
    rfl
  have hc_out : ∀ i, ¬ i ≤ q → c i = true := fun i hi => by simp only [c]; rw [dif_neg hi]
  have hcq : c q = false := by
    simp only [c]; rw [dif_pos le_rfl]
    have hl : (⟨q.val, Nat.lt_succ_of_le le_rfl⟩ : Fin (q.val + 1)) = Fin.last q.val :=
      Fin.ext rfl
    rw [hl]; exact hlast
  have hA : ∀ k (hk : k ≤ q),
      sumABelow m c k = sumABelow m' c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    unfold sumABelow
    rw [sum_lift q _ (fun i h => le_of_lt (lt_of_lt_of_le h.1 hk))]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_univ, true_and, hc_emb, Fin.lt_def, emb_val]
  have hB : ∀ k (hk : k ≤ q),
      sumBAbove m c k = sumBAbove m' c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    unfold sumBAbove
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin T => i ≤ q), filter_filter,
      filter_filter, sum_lift q _ (fun i h => h.2)]
    have h0 : univ.filter (fun i : Fin T => (k < i ∧ c i = false) ∧ ¬ i ≤ q) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro h hiq
      rw [hc_out i hiq] at h; exact absurd h.2 (by decide)
    rw [h0, Finset.sum_empty, add_zero]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    have hj : (j : ℕ) ≤ (q : ℕ) := Nat.le_of_lt_succ j.2
    simp only [mem_filter, mem_univ, true_and, hc_emb, Fin.lt_def,
      Fin.le_iff_val_le_val, emb_val, hj, and_true]
  have cA : ∀ k (hk : k ≤ q), c k = true → sumABelow m c k + sumBAbove m c k ≤ 3 * u := by
    intro k hk hck
    have := (hconf ⟨k.val, Nat.lt_succ_of_le hk⟩).1
    have e1 : c k = c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by rw [← hc_emb]; rfl
    rw [hA k hk, hB k hk]
    exact this (e1 ▸ hck)
  have cB : ∀ k (hk : k ≤ q), c k = false →
      3 * u < sumABelow m c k + sumBAbove m c k + m k := by
    intro k hk hck
    have := (hconf ⟨k.val, Nat.lt_succ_of_le hk⟩).2
    have e1 : c k = c' ⟨k.val, Nat.lt_succ_of_le hk⟩ := by rw [← hc_emb]; rfl
    rw [hA k hk, hB k hk]
    exact this (e1 ▸ hck)
  refine ⟨c, ?_, ?_⟩
  · intro k hk
    have hsucc := sumBAbove_succ m c ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    constructor
    · intro ha hb
      have hle1 : (⟨k + 1, hk⟩ : Fin T) ≤ q := by
        by_contra hn; rw [hc_out _ hn] at hb; exact absurd hb (by decide)
      have hle : (⟨k, by omega⟩ : Fin T) ≤ q := by
        rw [Fin.le_iff_val_le_val] at hle1 ⊢; simp at hle1 ⊢; omega
      have := cA _ hle ha
      rw [hsucc, if_pos hb] at this
      have := hpos ⟨k + 1, hk⟩
      omega
    · intro ha hb
      have hle : (⟨k, by omega⟩ : Fin T) ≤ q := by
        by_contra hn; rw [hc_out _ hn] at ha; exact absurd ha (by decide)
      have := cB _ hle ha
      rw [hsucc, if_neg (by rw [hb]; decide)] at this
      omega
  · rw [hcq]
    intro hcp
    -- `c p = B` contradicts the configuration condition at `p`
    have hpq' : p ≤ q := hpq.le
    have Cp := cB p hpq' hcp
    have Cq := cB q le_rfl hcq
    have hBq : sumBAbove m c q = 0 := by
      unfold sumBAbove
      apply Finset.sum_eq_zero
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [hc_out i (not_le.mpr hi.1)] at hi; exact absurd hi.2 (by decide)
    set β := ∑ i ∈ univ.filter (fun i : Fin T => i ≤ q ∧ c i = false), m i with hβ
    have F1 : sumABelow m c p ≤ ∑ i ∈ univ.filter (fun i : Fin T => i ≤ p), m i := by
      unfold sumABelow
      apply Finset.sum_le_sum_of_subset
      intro i; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1.le
    have F2 : sumBAbove m c p + m p ≤ β := by
      unfold sumBAbove
      rw [hβ, Finset.sum_filter, Finset.sum_filter]
      have : m p = ∑ i, (if p = i then m i else 0) := by rw [Finset.sum_ite_eq]; simp
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : p = i
      · subst hi; simp [hpq', hcp]
      · by_cases hpi : p < i
        · by_cases hci : c i = false
          · have hiq : i ≤ q := by
              by_contra hn; rw [hc_out i hn] at hci; exact absurd hci (by decide)
            simp [hpi, hci, hiq, hi]
          · simp [hci, hi]
        · simp [hpi, hi]
    have F3 : sumABelow m c q + β = ∑ i ∈ univ.filter (fun i : Fin T => i ≤ q), m i := by
      unfold sumABelow
      rw [hβ, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = q
      · subst hi; simp [hcq]
      · by_cases hiq : i ≤ q
        · have hlt : i < q := lt_of_le_of_ne hiq hi
          cases hci : c i <;> simp [hlt, hiq, hci]
        · have : ¬ i < q := fun h => hiq h.le
          simp [hiq, this]
    have F6 : ∑ i ∈ univ.filter (fun i : Fin T => i ≤ q), m i ≤ 4 * u := by
      rw [← hsum]; exact Finset.sum_le_sum_of_subset (filter_subset _ _)
    omega
