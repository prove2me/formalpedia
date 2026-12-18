-- Prove2me | solution 1 for QMAQCMASpecForr.claim_7_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:42.08638+00:00
-- url     : https://prove2.me/submissions/4f83f728-2ae4-4803-95e7-836381f19bcb

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Claim75Proof

/-- Padding a length-two index tuple by four copies of one index preserves every count mod 2. -/
lemma card_pad2 {ℓ : ℕ} (idx : Fin 2 → Fin ℓ) (a : Fin ℓ) (P : Fin ℓ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin 6 => P ((![idx 0, idx 1, a, a, a, a] : Fin 6 → Fin ℓ) j)).card
        % 2 = (Finset.univ.filter fun j : Fin 2 => P (idx j)).card % 2 := by
  simp only [Finset.card_filter, Fin.sum_univ_six, Fin.sum_univ_two]
  by_cases h0 : P (idx 0) <;> by_cases h1 : P (idx 1) <;> by_cases ha : P a <;>
    simp [h0, h1, ha]

/-- Padding a length-four index tuple by two copies of one index preserves every count mod 2. -/
lemma card_pad4 {ℓ : ℕ} (idx : Fin 4 → Fin ℓ) (a : Fin ℓ) (P : Fin ℓ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin 6 =>
        P ((![idx 0, idx 1, idx 2, idx 3, a, a] : Fin 6 → Fin ℓ) j)).card % 2 =
      (Finset.univ.filter fun j : Fin 4 => P (idx j)).card % 2 := by
  simp only [Finset.card_filter, Fin.sum_univ_six, Fin.sum_univ_four]
  by_cases h0 : P (idx 0) <;> by_cases h1 : P (idx 1) <;> by_cases h2 : P (idx 2) <;>
    by_cases h3 : P (idx 3) <;> by_cases ha : P a <;> simp [h0, h1, h2, h3, ha]

/-- If two index tuples have counts of equal parity for every predicate of the two relevant
kinds, then they have the same XOR sum and are simultaneously trivial. -/
lemma transfer {n ℓ m m' : ℕ} (s : Fin ℓ → Cube n) (idx : Fin m → Fin ℓ) (v : Fin m' → Fin ℓ)
    (hb : ∀ b : Fin n, (Finset.univ.filter fun j => s (v j) b = true).card % 2 =
      (Finset.univ.filter fun j => s (idx j) b = true).card % 2)
    (hi : ∀ i : Fin ℓ, (Finset.univ.filter fun j => v j = i).card % 2 =
      (Finset.univ.filter fun j => idx j = i).card % 2) :
    xorSum s v = xorSum s idx ∧ (TrivialIdx v ↔ TrivialIdx idx) := by
  constructor
  · funext b
    simp only [xorSum, Nat.odd_iff, hb b]
  · simp only [TrivialIdx, Nat.even_iff, hi]

/-- A multiset that is not good has a nontrivial vanishing XOR identity of length six. -/
lemma exists_six {n ℓ : ℕ} (s : Fin ℓ → Cube n) (hs : ¬ IsGood s) :
    ∃ v : Fin 6 → Fin ℓ, ¬ TrivialIdx v ∧ xorSum s v = zeroC n := by
  unfold IsGood at hs
  push Not at hs
  obtain ⟨k, hk, idx, hx, hnt⟩ := hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · change Fin 2 → Fin ℓ at idx
    change xorSum s idx = zeroC n at hx
    change ¬ TrivialIdx idx at hnt
    obtain ⟨h1, h2⟩ := transfer s idx (![idx 0, idx 1, idx 0, idx 0, idx 0, idx 0])
      (fun b => card_pad2 idx (idx 0) (fun x => s x b = true))
      (fun i => card_pad2 idx (idx 0) (fun x => x = i))
    exact ⟨_, fun h => hnt (h2.mp h), h1.trans hx⟩
  · change Fin 4 → Fin ℓ at idx
    change xorSum s idx = zeroC n at hx
    change ¬ TrivialIdx idx at hnt
    obtain ⟨h1, h2⟩ := transfer s idx (![idx 0, idx 1, idx 2, idx 3, idx 0, idx 0])
      (fun b => card_pad4 idx (idx 0) (fun x => s x b = true))
      (fun i => card_pad4 idx (idx 0) (fun x => x = i))
    exact ⟨_, fun h => hnt (h2.mp h), h1.trans hx⟩
  · exact ⟨idx, hnt, hx⟩

/-- Splitting a count according to whether the index is `i`. -/
lemma split_count {n ℓ : ℕ} (v : Fin 6 → Fin ℓ) (i : Fin ℓ) (b : Fin n) (t : Fin ℓ → Cube n) :
    (Finset.univ.filter fun k : Fin 6 => t (v k) b = true).card =
      (if t i b = true then (Finset.univ.filter fun k : Fin 6 => v k = i).card else 0) +
        (Finset.univ.filter fun k : Fin 6 => v k ≠ i ∧ t (v k) b = true).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun k : Fin 6 => t (v k) b = true) (fun k => v k = i)]
  congr 1
  · rw [Finset.filter_filter]
    split_ifs with hti
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨by rw [h]; exact hti, h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro k - ⟨h1, h2⟩
      rw [h2] at h1
      exact hti h1
  · rw [Finset.filter_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm

/-- For a nontrivial index tuple of length six, at most `(2^n)^(ℓ-1)` tuples satisfy the
identity: the entry with odd multiplicity is determined by the others. -/
lemma card_xor_zero_le {n ℓ : ℕ} (v : Fin 6 → Fin ℓ) (hv : ¬ TrivialIdx v) :
    (Finset.univ.filter fun s : Fin ℓ → Cube n => xorSum s v = zeroC n).card ≤
      (2 ^ n) ^ (ℓ - 1) := by
  unfold TrivialIdx at hv
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  rw [Nat.not_even_iff_odd] at hi
  have hcard : Fintype.card ({j : Fin ℓ // j ≠ i} → Cube n) = (2 ^ n) ^ (ℓ - 1) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun (s : Fin ℓ → Cube n) (j : {j : Fin ℓ // j ≠ i}) => s j.1)
    (fun _ _ => Finset.mem_univ _)
  intro s hs s' hs' hss'
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
  have hoff : ∀ j, j ≠ i → s j = s' j := fun j hj => congrFun hss' ⟨j, hj⟩
  funext j
  by_cases hj : j = i
  · subst hj
    funext b
    have hb := congrFun hs b
    have hb' := congrFun hs' b
    simp only [xorSum, zeroC, decide_eq_false_iff_not, Nat.not_odd_iff_even] at hb hb'
    have hrest : (Finset.univ.filter fun k : Fin 6 => v k ≠ j ∧ s (v k) b = true) =
        (Finset.univ.filter fun k : Fin 6 => v k ≠ j ∧ s' (v k) b = true) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← hoff _ h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [hoff _ h1]; exact h2⟩
    rw [split_count v j b s] at hb
    rw [split_count v j b s', ← hrest] at hb'
    rw [Nat.odd_iff] at hi
    rw [Nat.even_iff] at hb hb'
    have key : ∀ (C R : ℕ) (b1 b2 : Bool), C % 2 = 1 →
        ((if b1 = true then C else 0) + R) % 2 = 0 →
        ((if b2 = true then C else 0) + R) % 2 = 0 → b1 = b2 := by
      intro C R b1 b2 hC h1 h2
      rcases b1 with _ | _ <;> rcases b2 with _ | _ <;> simp at h1 h2 ⊢ <;> omega
    exact key _ _ _ _ hi hb hb'
  · exact hoff j hj

/-- The number of tuples that are not good is at most `ℓ^6 (2^n)^(ℓ-1)`. -/
lemma card_bad_le {n ℓ : ℕ} :
    (Finset.univ.filter fun s : Fin ℓ → Cube n => ¬ IsGood s).card ≤
      ℓ ^ 6 * (2 ^ n) ^ (ℓ - 1) := by
  calc (Finset.univ.filter fun s : Fin ℓ → Cube n => ¬ IsGood s).card
      ≤ ((Finset.univ.filter fun v : Fin 6 → Fin ℓ => ¬ TrivialIdx v).biUnion
          fun v => Finset.univ.filter fun s : Fin ℓ → Cube n => xorSum s v = zeroC n).card := by
        apply Finset.card_le_card
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨v, hv1, hv2⟩ := exists_six s hs
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hv1, hv2⟩
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin 6 → Fin ℓ => ¬ TrivialIdx v),
          (Finset.univ.filter fun s : Fin ℓ → Cube n => xorSum s v = zeroC n).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin 6 → Fin ℓ => ¬ TrivialIdx v), (2 ^ n) ^ (ℓ - 1) := by
        apply Finset.sum_le_sum
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact card_xor_zero_le v hv
    _ ≤ ∑ _v : Fin 6 → Fin ℓ, (2 ^ n) ^ (ℓ - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ℓ ^ 6 * (2 ^ n) ^ (ℓ - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

end Claim75Proof

/-- **Claim 7.5** (proof of Lemma 7.3; arXiv:2511.09551v2, p. 33). Except with probability
`ℓ⁶/2^n` over a uniformly random multiset `S` of size `ℓ`, `S` is good. -/
theorem solution (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    sProb (fun s : Fin ℓ → Cube n => ¬ IsGood s) ≤ (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n := by
  unfold sProb
  have h := Claim75Proof.card_bad_le (n := n) (ℓ := ℓ)
  have h' : ((Finset.univ.filter fun s : Fin ℓ → Cube n => ¬ IsGood s).card : ℝ) ≤
      (ℓ : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ (ℓ - 1) := by
    exact_mod_cast h
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h'
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [show n * (m + 1) = n * m + n by ring, pow_add, pow_mul, one_div,
    inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ ((m + 1 : ℕ) : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ m := by
        convert h' using 3
        ext s
        simp
    _ = ((2 : ℝ) ^ n) ^ m * 2 ^ n * (((m + 1 : ℕ) : ℝ) ^ 6 / 2 ^ n) := by
        field_simp
