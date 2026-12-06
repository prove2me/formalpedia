-- Prove2me | solution 1 for PvsNP.padded_binary_intervals_recover_labels_from_sound_block_hits
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T22:31:04.008287+00:00
-- url     : https://prove2.me/submissions/606c0635-4931-4512-9882-2c1714f8b142

import Mathlib

set_option autoImplicit false

namespace PvsNP.SublinearRayCoverage

def packetPrefix (length payload : ℕ) : ℕ :=
  (2^(length+1) - 1) * 2^(length+1) + payload

def blockStart (encoded padding : ℕ) : ℕ := encoded * 2^padding

def gapSpan (divisor start : ℕ) : ℕ :=
  2^(start.log2 + 1 - (start.log2 + 1) / divisor)

theorem packetPrefix_spec (length payload : ℕ) (fits : payload < 2^length) :
    2^(2*length+1) ≤ packetPrefix length payload ∧
    packetPrefix length payload < 2^(2*length+2) ∧
    packetPrefix length payload % 2^length = payload := by
  have powPos : 0 < (2:ℕ)^length := Nat.two_pow_pos _
  have twice : (2:ℕ)^(length+1) = 2^length * 2 := by simp [pow_succ]
  have lowerUnit : 2^length ≤ (2:ℕ)^(length+1) - 1 := by omega
  constructor
  · have product := Nat.mul_le_mul_right (2^(length+1)) lowerUnit
    unfold packetPrefix
    have exponent : (2:ℕ)^(2*length+1) = 2^length * 2^(length+1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [exponent]
    omega
  constructor
  · have upper := calc
      (2^(length+1) - 1) * 2^(length+1) + payload
          < (2^(length+1) - 1) * 2^(length+1) + 2^(length+1) := by omega
      _ = (2:ℕ)^(length+1) * 2^(length+1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^(length+1) by omega)]
      _ = 2^(2*length+2) := by
        rw [← pow_add]
        congr 1
        omega
    exact upper
  · unfold packetPrefix
    rw [twice, ← Nat.mul_assoc, Nat.mul_right_comm]
    simp [Nat.add_mod, Nat.mod_eq_of_lt fits]

theorem block_read (bits encoded padding n : ℕ) (pLow : 2^bits ≤ encoded)
    (pHigh : encoded < 2^(bits+1)) (lower : blockStart encoded padding ≤ n)
    (upper : n < blockStart encoded padding + 2^padding) :
    n / 2^padding = encoded ∧ n.log2 = bits + padding := by
  have hi : n < (encoded+1) * 2^padding := by
    simpa [blockStart, Nat.add_mul] using upper
  refine ⟨Nat.div_eq_of_lt_le lower hi, ?_⟩
  have lo : 2^(bits+padding) ≤ n := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ pLow).trans lower
  have hi' : n < 2^(bits+padding+1) := by
    rw [show bits+padding+1 = (bits+1)+padding by omega, pow_add]
    exact hi.trans_le (Nat.mul_le_mul_right _ pHigh)
  exact (Nat.log2_eq_iff (n := n) (k := bits+padding) (by
    have positive := Nat.two_pow_pos (bits+padding)
    omega)).mpr ⟨lo, hi'⟩

theorem gapSpan_fits_packet (m value a b : ℕ) (fits : value < 2^m)
    (bpos : 0 < b) (aLarge : 2*b ≤ a+2) :
    gapSpan b (blockStart (packetPrefix m value) (a*(m+1))) ≤ 2^(a*(m+1)) := by
  obtain ⟨pLow, pHigh, _⟩ := packetPrefix_spec m value fits
  let start := blockStart (packetPrefix m value) (a*(m+1))
  have pos : 0 < (2:ℕ)^(a*(m+1)) := Nat.two_pow_pos _
  have atStart := (block_read (2*m+1) (packetPrefix m value) (a*(m+1)) start
    pLow pHigh (by rfl) (by change start < start + 2^(a*(m+1)); omega)).2
  have size : start.log2 + 1 = (a+2)*(m+1) := by
    rw [atStart]
    ring
  have quotient : 2*(m+1) ≤ ((a+2)*(m+1))/b := by
    apply (Nat.le_div_iff_mul_le bpos).mpr
    calc
      (2*(m+1))*b = (2*b)*(m+1) := by ring
      _ ≤ (a+2)*(m+1) := Nat.mul_le_mul_right _ aLarge
  have exponent : (a+2)*(m+1) - ((a+2)*(m+1))/b ≤ a*(m+1) := by
    have split : (a+2)*(m+1) = a*(m+1) + 2*(m+1) := by ring
    omega
  change 2^(start.log2+1 - (start.log2+1)/b) ≤ _
  rw [size]
  exact Nat.pow_le_pow_right (by decide) exponent

/-- Sound acceptance somewhere in a padded binary interval recovers the
label of that interval if a short wholly positive block guarantees a hit. -/
theorem padded_interval_classifier (m value a b threshold : ℕ) (fits : value < 2^m)
    (bpos : 0 < b) (aLarge : 2*b ≤ a+2) (wanted : Prop)
    (late : threshold ≤ blockStart (packetPrefix m value) (a*(m+1)))
    (replay certified : ℕ → Prop) (sound : ∀ n, certified n → replay n)
    (correct : ∀ n, blockStart (packetPrefix m value) (a*(m+1)) ≤ n →
      n < blockStart (packetPrefix m value) (a*(m+1)) + 2^(a*(m+1)) →
      (replay n ↔ wanted))
    (cover : ∀ N ≥ threshold, (∀ n, N ≤ n → n < N + gapSpan b N → replay n) →
      ∃ n, N ≤ n ∧ n < N + gapSpan b N ∧ certified n) :
    (∃ n, blockStart (packetPrefix m value) (a*(m+1)) ≤ n ∧
        n < blockStart (packetPrefix m value) (a*(m+1)) + 2^(a*(m+1)) ∧ certified n) ↔ wanted := by
  let start := blockStart (packetPrefix m value) (a*(m+1))
  have span := gapSpan_fits_packet m value a b fits bpos aLarge
  change (∃ n, start ≤ n ∧ n < start + 2^(a*(m+1)) ∧ certified n) ↔ wanted
  constructor
  · rintro ⟨n, lo, hi, proof⟩
    exact (correct n lo hi).mp (sound n proof)
  · intro yes
    obtain ⟨n, lo, hi, proof⟩ := cover start late fun n lo hi =>
      (correct n lo (hi.trans_le (Nat.add_le_add_left span start))).mpr yes
    exact ⟨n, lo, hi.trans_le (Nat.add_le_add_left span start), proof⟩


end PvsNP.SublinearRayCoverage

open PvsNP.SublinearRayCoverage

theorem solution (m value a b threshold : ℕ)
    (fits : value < 2^m) (bpos : 0 < b) (paddingFits : 2*b ≤ a+2)
    (wanted : Prop) (replay certified : ℕ → Prop) :
    let packet := (2^(m+1) - 1) * 2^(m+1) + value
    let s := a*(m+1)
    let start := packet * 2^s
    let gap := fun N : ℕ => 2^(N.log2 + 1 - (N.log2 + 1)/b)
    threshold ≤ start →
    (∀ n, certified n → replay n) →
    (∀ n, start ≤ n → n < start + 2^s → (replay n ↔ wanted)) →
    (∀ N ≥ threshold, (∀ n, N ≤ n → n < N + gap N → replay n) →
      ∃ n, N ≤ n ∧ n < N + gap N ∧ certified n) →
    (∀ n, start ≤ n → n < start + 2^s →
      n.log2 + 1 = (a+2)*(m+1) ∧ (n / 2^s) % 2^m = value) ∧
    ((∃ n, start ≤ n ∧ n < start + 2^s ∧ certified n) ↔ wanted) := by
  dsimp only
  intro late sound correct cover
  constructor
  · intro n low high
    obtain ⟨pLow, pHigh, payload⟩ := packetPrefix_spec m value fits
    obtain ⟨decoded, size⟩ :=
      block_read (2*m+1) (packetPrefix m value) (a*(m+1)) n pLow pHigh low high
    refine ⟨?_, ?_⟩
    · rw [size]
      ring
    · rw [decoded]
      exact payload
  · exact PvsNP.SublinearRayCoverage.padded_interval_classifier m value a b threshold
      fits bpos paddingFits wanted late replay certified sound correct cover
