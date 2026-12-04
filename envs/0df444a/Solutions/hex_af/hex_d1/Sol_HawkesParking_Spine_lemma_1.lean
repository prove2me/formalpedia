-- Prove2me | solution 1 for HawkesParking.Spine.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:53:37.267085+00:00
-- url     : https://prove2.me/submissions/0b5f65bf-f868-4c6c-b5a0-07985deef4cd

import Mathlib
import Definitions.hex_e3.hex_88.Def_HawkesParking_Spine_Model

open Finset HawkesParking.Spine Fin.NatCast Fin.CommRing

namespace HPLemma1

/-- Cycle lemma: a periodic integer sequence with period sum `-1` has exactly one rotation
whose proper partial sums are all nonnegative. -/
theorem cycle (n : ℕ) (hn : 0 < n) (x : ℕ → ℤ) (hper : ∀ t, x (t + n) = x t)
    (hsum : ∑ t ∈ range n, x t = -1) :
    ((univ : Finset (Fin n)).filter
      (fun s : Fin n => ∀ j < n, 1 ≤ j → 0 ≤ ∑ m ∈ range j, x (s.val + m))).card = 1 := by
  set P : ℕ → ℤ := fun t => ∑ m ∈ range t, x m with hP
  have hshift : ∀ s j, ∑ m ∈ range j, x (s + m) = P (s + j) - P s := by
    intro s j; simp only [hP, Finset.sum_range_add]; ring
  have hPn : ∀ t, P (t + n) = P t - 1 := by
    intro t
    have h2 : ∑ m ∈ range t, x (n + m) = P t := by
      simp only [hP]; refine Finset.sum_congr rfl fun m _ => ?_; rw [add_comm, hper]
    have h3 : P n = -1 := hsum
    have h4 : P (n + t) = P n + ∑ m ∈ range t, x (n + m) := by
      simp only [hP, Finset.sum_range_add]
    rw [add_comm t n, h4, h2, h3]; ring
  obtain ⟨t0, ht0, hmin⟩ := Finset.exists_min_image (range n) P ⟨0, by simpa using hn⟩
  have hex : ∃ t, t < n ∧ ∀ u < n, P t ≤ P u :=
    ⟨t0, by simpa using ht0, fun u hu => hmin u (by simpa using hu)⟩
  classical
  set s := Nat.find hex with hs
  have hs1 : s < n ∧ ∀ u < n, P s ≤ P u := Nat.find_spec hex
  have hs2 : ∀ u < s, P s < P u := by
    intro u hu
    have hnot := Nat.find_min hex hu
    push_neg at hnot
    obtain ⟨v, hv, hlt⟩ := hnot (lt_trans hu hs1.1)
    exact lt_of_le_of_lt (hs1.2 v hv) hlt
  refine Finset.card_eq_one.mpr ⟨⟨s, hs1.1⟩, ?_⟩
  ext s'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hW
    -- uniqueness
    have key : ∀ a b : ℕ, a < b → b < n →
        (∀ j, 1 ≤ j → j < n → 0 ≤ P (a + j) - P a) →
        (∀ j, 1 ≤ j → j < n → 0 ≤ P (b + j) - P b) → False := by
      intro a b hab hb Wa Wb
      have h1 := Wa (b - a) (by omega) (by omega)
      have h2 := Wb (n - b + a) (by omega) (by omega)
      rw [show a + (b - a) = b by omega] at h1
      rw [show b + (n - b + a) = a + n by omega, hPn] at h2
      linarith
    have Ws : ∀ j, 1 ≤ j → j < n → 0 ≤ P (s + j) - P s := by
      intro j hj1 hjn
      by_cases hsj : s + j < n
      · linarith [hs1.2 _ hsj]
      · have := hs2 (s + j - n) (by omega)
        rw [show s + j = (s + j - n) + n by omega, hPn]
        linarith
    have Ws' : ∀ j, 1 ≤ j → j < n → 0 ≤ P (s'.val + j) - P s'.val := by
      intro j hj1 hjn; rw [← hshift]; exact hW j hjn hj1
    apply Fin.ext
    rcases lt_trichotomy s'.val s with h | h | h
    · exact (key _ _ h hs1.1 Ws' Ws).elim
    · exact h
    · exact (key _ _ h s'.isLt Ws Ws').elim
  · rintro rfl j hjn hj1
    rw [hshift]
    show 0 ≤ P (s + j) - P s
    by_cases hsj : s + j < n
    · linarith [hs1.2 _ hsj]
    · have := hs2 (s + j - n) (by omega)
      rw [show s + j = (s + j - n) + n by omega, hPn]
      linarith

/-- For a monotone `s`, `s m ≤ c` iff at least `m + 1` entries are `≤ c`. -/
theorem mono_le_iff {k : ℕ} (s : Fin k → ℕ) (hs : Monotone s) (m : Fin k) (c : ℕ) :
    s m ≤ c ↔ m.val + 1 ≤ (univ.filter fun i => s i ≤ c).card := by
  constructor
  · intro h
    have : Finset.Iic m ⊆ univ.filter fun i => s i ≤ c := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_trans (hs hi) h
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    exact this
  · intro h
    by_contra hc
    push_neg at hc
    have : (univ.filter fun i => s i ≤ c) ⊆ Finset.Iio m := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hmi
      push_neg at hmi
      have := hs hmi
      omega
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

theorem sort_iff {k : ℕ} (π : Fin k → ℕ) :
    (∀ i : Fin k, sortNat π i ≤ (i : ℕ) + 1) ↔
      ∀ j, 1 ≤ j → j ≤ k → j ≤ (univ.filter fun i => π i ≤ j).card := by
  have hcard : ∀ c, (univ.filter fun i => sortNat π i ≤ c).card =
      (univ.filter fun i => π i ≤ c).card := by
    intro c
    refine Finset.card_equiv (Tuple.sort π) ?_
    intro i; rw [Finset.mem_filter, Finset.mem_filter]; simp [sortNat]
  have hmono : Monotone (sortNat π) := Tuple.monotone_sort π
  constructor
  · intro h j hj1 hjk
    have := (mono_le_iff _ hmono ⟨j - 1, by omega⟩ j).mp (by
      have := h ⟨j - 1, by omega⟩; simp only at this; omega)
    rw [hcard] at this
    simp only at this
    omega
  · intro h i
    rw [mono_le_iff _ hmono i, hcard]
    exact h (i + 1) (by omega) (by omega)

def Park (k : ℕ) (g : Fin k → Fin (k + 1)) : Prop :=
  ∀ j < k + 1, 1 ≤ j → j ≤ (univ.filter fun i => 1 ≤ (g i).val ∧ (g i).val ≤ j).card

instance (k : ℕ) : DecidablePred (Park k) := fun g => by unfold Park; infer_instance

theorem pf_card (k : ℕ) :
    (parkingFunctions k).card = ((univ : Finset (Fin k → Fin (k + 1))).filter (Park k)).card := by
  symm
  refine Finset.card_bij (fun g _ => fun i => (g i).val) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Park] at hg
    have hall : ∀ i, 1 ≤ (g i).val := by
      intro i
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
      have h1 := hg k (by omega) hk
      have hle := Finset.card_le_univ (univ.filter fun i => 1 ≤ (g i).val ∧ (g i).val ≤ k)
      rw [Fintype.card_fin] at hle
      have heq := Finset.eq_univ_of_card (univ.filter fun i => 1 ≤ (g i).val ∧ (g i).val ≤ k)
        (by rw [Fintype.card_fin]; omega)
      have : i ∈ univ.filter fun i => 1 ≤ (g i).val ∧ (g i).val ≤ k := by rw [heq]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.1
    simp only [parkingFunctions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ⟨hall i, by have := (g i).isLt; omega⟩, ?_⟩
    rw [sort_iff]
    intro j hj1 hjk
    have := hg j (by omega) hj1
    convert this using 3
    simp [hall]
  · intro a _ b _ hab
    funext i
    exact Fin.ext (congrFun hab i)
  · intro π hπ
    simp only [parkingFunctions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hπ
    obtain ⟨hr, hs⟩ := hπ
    refine ⟨fun i => ⟨π i, by have := (hr i).2; omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Park]
    rw [sort_iff] at hs
    intro j hjk hj1
    have := hs j hj1 (by omega)
    convert this using 3
    simp [(hr _).1]

theorem count_split {k : ℕ} (v : Fin k → ℕ) (j : ℕ) :
    (univ.filter fun i => 1 ≤ v i ∧ v i ≤ j + 1).card =
      (univ.filter fun i => 1 ≤ v i ∧ v i ≤ j).card + (univ.filter fun i => v i = j + 1).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem shift_count {k : ℕ} (f : Fin k → Fin (k + 1)) (c : Fin (k + 1)) (j : ℕ) (hj : j ≤ k) :
    (univ.filter fun i => 1 ≤ (f i + c).val ∧ (f i + c).val ≤ j).card =
      ∑ m ∈ range j, (univ.filter fun i => f i = (((1 - c).val + m : ℕ) : Fin (k + 1))).card := by
  induction j with
  | zero =>
    simp only [Finset.sum_range_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; omega
  | succ j ih =>
    rw [count_split, ih (by omega), Finset.sum_range_succ]
    congr 1
    refine Finset.card_equiv (Equiv.refl _) fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.refl_apply]
    have hlt : j + 1 < k + 1 := by omega
    constructor
    · intro h
      have h' : f i + c = ((j + 1 : ℕ) : Fin (k + 1)) := by
        apply Fin.ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt, h]
      rw [eq_sub_of_add_eq h']
      push_cast [Fin.cast_val_eq_self]; ring
    · intro h
      rw [h]
      have : ((((1 - c).val + j : ℕ) : Fin (k + 1)) + c) = ((j + 1 : ℕ) : Fin (k + 1)) := by
        push_cast [Fin.cast_val_eq_self]; ring
      rw [this, Fin.val_natCast, Nat.mod_eq_of_lt hlt]

theorem one_rotation (k : ℕ) (f : Fin k → Fin (k + 1)) :
    (univ.filter fun c : Fin (k + 1) => Park k (fun i => f i + c)).card = 1 := by
  set N : ℕ → ℕ := fun t => (univ.filter fun i => f i = ((t : ℕ) : Fin (k + 1))).card with hN
  have hcyc := cycle (k + 1) (by omega) (fun t => (N t : ℤ) - 1)
    (by intro t; simp [hN])
    (by
      rw [Finset.sum_sub_distrib]
      have : ∑ t ∈ range (k + 1), N t = k := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [hN, Fin.cast_val_eq_self]
        rw [← Finset.card_eq_sum_card_fiberwise (by simp)]
        simp
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← Nat.cast_sum, this]; push_cast; ring)
  refine Eq.trans ?_ hcyc
  refine Finset.card_equiv (Equiv.subLeft 1) fun c => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subLeft_apply, Park]
  refine forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun hj1 => ?_
  rw [shift_count f c j (by omega), Finset.sum_sub_distrib]
  simp only [hN, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum]
  constructor <;> intro h <;> omega

theorem shift_invariant (k : ℕ) (c : Fin (k + 1)) :
    ((univ : Finset (Fin k → Fin (k + 1))).filter fun f => Park k (fun i => f i + c)).card =
      ((univ : Finset (Fin k → Fin (k + 1))).filter (Park k)).card := by
  refine Finset.card_equiv (Equiv.addRight (fun _ => c)) fun f => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
  exact Iff.rfl

end HPLemma1

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (HawkesParking.Spine.parkingFunctions k).card = (k + 1) ^ (k - 1) := by
  rw [HPLemma1.pf_card]
  have h : ∑ f : Fin k → Fin (k + 1),
      (univ.filter fun c : Fin (k + 1) => HPLemma1.Park k (fun i => f i + c)).card =
      ∑ c : Fin (k + 1), ((univ : Finset (Fin k → Fin (k + 1))).filter
        fun f => HPLemma1.Park k (fun i => f i + c)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  simp only [HPLemma1.one_rotation, HPLemma1.shift_invariant, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_pi, Finset.prod_const, smul_eq_mul, mul_one] at h
  have hpow : (k + 1) ^ k = (k + 1) * (k + 1) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at h
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
