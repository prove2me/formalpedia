-- Prove2me | solution 1 for KellyRSN.PartialBalance.scaleOutward_equilibrium_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:28:55.895367+00:00
-- url     : https://prove2.me/submissions/5403529f-bfd9-492a-b226-10e94d7ca3db

import Mathlib
import Definitions.hex_1f.hex_5a.Def_KellyRSN_PartialBalance_IsKellyRates
import Definitions.hex_9f.hex_37.Def_KellyRSN_PartialBalance_IsEquilibriumDist
import Definitions.hex_6f.hex_47.Def_KellyRSN_PartialBalance_IsPartialBalance
import Definitions.hex_8f.hex_bf.Def_KellyRSN_PartialBalance_scaleOutward

open scoped ENNReal NNReal

open KellyRSN.PartialBalance

lemma scaleOutward_cancel (a b y z : ℝ≥0∞) (c : ℝ≥0) (hc1 : c ≠ 1)
    (h : a + b = y + z) (hfin : a + b ≠ ⊤) :
    a + (c : ℝ≥0∞) * b = y + c * z ↔ a = y := by
  have hyz : y + z ≠ ⊤ := h ▸ hfin
  have ha : a ≠ ⊤ := fun h' => hfin (by simp [h'])
  have hb : b ≠ ⊤ := fun h' => hfin (by simp [h'])
  have hy : y ≠ ⊤ := fun h' => hyz (by simp [h'])
  have hz : z ≠ ⊤ := fun h' => hyz (by simp [h'])
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift y to ℝ≥0 using hy
  lift z to ℝ≥0 using hz
  norm_cast at h ⊢
  rw [← NNReal.coe_inj] at h ⊢
  rw [← NNReal.coe_inj]
  push_cast at h ⊢
  have hc : (c : ℝ) - 1 ≠ 0 := by
    intro h'
    apply hc1
    exact NNReal.eq (by simpa using (sub_eq_zero.mp h'))
  constructor
  · intro h2
    have h3 : ((c : ℝ) - 1) * ((b : ℝ) - z) = 0 := by linear_combination h2 - h
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 hc
    · linarith
  · intro h2
    have hbz : (b : ℝ) = z := by linarith
    rw [h2, hbz]

lemma tsum_split_compl {S : Type*} (f : S → ℝ≥0∞) (A : Set S) :
    ∑' k, f k = ∑' k : A, f k + ∑' k : ↑Aᶜ, f k :=
  (ENNReal.summable.tsum_add_tsum_compl ENNReal.summable).symm

open Classical in
theorem solution
    {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : S → S → ℝ≥0∞) (hq : IsKellyRates q)
    (π : S → ℝ≥0∞) (hπ : IsEquilibriumDist q π)
    (A : Set S) (c : ℝ≥0) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (∃ B : ℝ≥0∞, IsEquilibriumDist (scaleOutward q A c)
        (fun j => if j ∈ A then B * π j else B * (c : ℝ≥0∞) * π j)) ↔
      IsPartialBalance q π A := by
  obtain ⟨hpos, hsum, hbal⟩ := hπ
  have hπfin : ∀ j, π j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ ENNReal.le_tsum j)
  have hc0' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hout : ∀ j ∈ A, ∑' k, scaleOutward q A c j k
      = ∑' k : A, q j k + c * ∑' k : ↑Aᶜ, q j k := by
    intro j hj
    rw [tsum_split_compl _ A]
    congr 1
    · refine tsum_congr fun k => ?_
      simp [scaleOutward, k.2]
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hk : (k : S) ∉ A := k.2
      simp [scaleOutward, hj, hk]
  have hout' : ∀ j ∉ A, ∀ k, scaleOutward q A c j k = q j k := fun j hj k => by
    simp [scaleOutward, hj]
  have hinA : ∀ B : ℝ≥0∞, ∀ j ∈ A,
      ∑' k, (if k ∈ A then B * π k else B * (c : ℝ≥0∞) * π k) * scaleOutward q A c k j
        = B * (∑' k : A, π k * q k j + c * ∑' k : ↑Aᶜ, π k * q k j) := by
    intro B j hj
    rw [tsum_split_compl _ A, mul_add]
    simp only [← ENNReal.tsum_mul_left]
    congr 1
    · refine tsum_congr fun k => ?_
      simp [scaleOutward, k.2, hj]; ring
    · refine tsum_congr fun k => ?_
      have hk : (k : S) ∉ A := k.2
      simp [scaleOutward, hk]; ring
  have hnotA : ∀ B : ℝ≥0∞, ∀ j ∉ A,
      (if j ∈ A then B * π j else B * (c : ℝ≥0∞) * π j) * ∑' k, scaleOutward q A c j k
        = ∑' k, (if k ∈ A then B * π k else B * (c : ℝ≥0∞) * π k) * scaleOutward q A c k j := by
    intro B j hj
    rw [if_neg hj]
    simp only [hout' j hj]
    rw [mul_assoc, hbal j, tsum_split_compl (fun k => π k * q k j) A, tsum_split_compl _ A,
      mul_add]
    simp only [← ENNReal.tsum_mul_left]
    congr 1
    · refine tsum_congr fun k => ?_
      simp [scaleOutward, k.2, hj]; ring
    · refine tsum_congr fun k => ?_
      have hk : (k : S) ∉ A := k.2
      simp [scaleOutward, hk]; ring
  have hνsum : ∀ B : ℝ≥0∞, ∑' k, (if k ∈ A then B * π k else B * (c : ℝ≥0∞) * π k)
      = B * (∑' k : A, π k + c * ∑' k : ↑Aᶜ, π k) := by
    intro B
    rw [tsum_split_compl _ A, mul_add]
    simp only [← ENNReal.tsum_mul_left]
    congr 1
    · refine tsum_congr fun k => ?_
      simp [k.2]
    · refine tsum_congr fun k => ?_
      have hk : (k : S) ∉ A := k.2
      simp [hk]; ring
  have hkey : ∀ B : ℝ≥0∞, B ≠ 0 → B ≠ ⊤ → ∀ j ∈ A,
      ((if j ∈ A then B * π j else B * (c : ℝ≥0∞) * π j) * ∑' k, scaleOutward q A c j k
        = ∑' k, (if k ∈ A then B * π k else B * (c : ℝ≥0∞) * π k) * scaleOutward q A c k j ↔
      π j * ∑' k : A, q j k = ∑' k : A, π k * q k j) := by
    intro B h0 htop j hj
    have horig := hbal j
    rw [tsum_split_compl (fun k => q j k) A, tsum_split_compl (fun k => π k * q k j) A,
      mul_add] at horig
    have hfin : π j * ∑' k, q j k ≠ ⊤ := ENNReal.mul_ne_top (hπfin j) (hq.2.1 j)
    rw [tsum_split_compl (fun k => q j k) A, mul_add] at hfin
    rw [if_pos hj, hout j hj, hinA B j hj, mul_assoc, ENNReal.mul_right_inj h0 htop, mul_add,
      mul_left_comm (π j) (c : ℝ≥0∞)]
    exact scaleOutward_cancel _ _ _ _ c hc1 horig hfin
  constructor
  · rintro ⟨B, hνpos, hνsum', hνbal⟩ j hj
    have hp := hνpos j
    simp only [if_pos hj] at hp
    have h0 : B ≠ 0 := left_ne_zero_of_mul hp.ne'
    have hle := ENNReal.le_tsum (f := fun j => if j ∈ A then B * π j else B * (c : ℝ≥0∞) * π j) j
    rw [hνsum'] at hle
    simp only [if_pos hj] at hle
    have htop : B ≠ ⊤ := by
      intro hB
      rw [hB, ENNReal.top_mul (hpos j).ne'] at hle
      exact absurd hle (by simp)
    exact (hkey B h0 htop j hj).1 (hνbal j)
  · intro hpb
    set W := ∑' k : A, π k + (c : ℝ≥0∞) * ∑' k : ↑Aᶜ, π k with hW
    have hW0 : W ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := add_eq_zero.1 h
      have h3 : ∑' k : ↑Aᶜ, π k = 0 := (mul_eq_zero.1 h2).resolve_left hc0'
      have : ∑' k, π k = 0 := by rw [tsum_split_compl _ A, h1, h3, add_zero]
      rw [hsum] at this
      exact one_ne_zero this
    have hWtop : W ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top hctop ?_⟩
      · exact ne_top_of_le_ne_top (by rw [hsum]; exact ENNReal.one_ne_top)
          (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective π)
      · exact ne_top_of_le_ne_top (by rw [hsum]; exact ENNReal.one_ne_top)
          (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective π)
    have hB0 : W⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hWtop
    have hBtop : W⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hW0
    refine ⟨W⁻¹, fun j => ?_, ?_, fun j => ?_⟩
    · by_cases hj : j ∈ A
      · simp only [if_pos hj]
        exact ENNReal.mul_pos hB0 (hpos j).ne'
      · simp only [if_neg hj]
        exact ENNReal.mul_pos (mul_ne_zero hB0 hc0') (hpos j).ne'
    · rw [hνsum]
      exact ENNReal.inv_mul_cancel hW0 hWtop
    · by_cases hj : j ∈ A
      · exact (hkey W⁻¹ hB0 hBtop j hj).2 (hpb j hj)
      · exact hnotA W⁻¹ j hj
