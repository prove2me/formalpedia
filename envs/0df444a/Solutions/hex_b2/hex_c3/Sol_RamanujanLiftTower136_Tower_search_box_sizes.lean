-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.search_box_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:44:25.346226+00:00
-- url     : https://prove2.me/submissions/e0c3e24f-9769-4297-918b-7621a6c2f3f8

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower.BX136

theorem box_card (p : ℕ) : (coordinateBox p).card = (2 * coefficientBound p + 1) ^ 8 := by
  unfold coordinateBox
  rw [Finset.card_image_of_injective]
  · simp
  · intro v w h
    funext s
    have := congrFun h s
    simp only [sub_left_inj, Nat.cast_inj] at this
    exact Fin.ext this

theorem box_card_le (p : ℕ) (hp : 1 ≤ p) :
    ((coordinateBox p).card : ℝ) ≤ 45 ^ 8 * (p : ℝ) ^ 2 := by
  rw [box_card]
  set q := Real.sqrt (Real.sqrt p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq1 : 1 ≤ q := by
    simp only [q]
    rw [Real.one_le_sqrt, Real.one_le_sqrt]; exact hp1
  have hq8 : q ^ 8 = (p : ℝ) ^ 2 := by
    have h1 : q ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
    calc q ^ 8 = ((q ^ 2) ^ 2) ^ 2 := by ring
      _ = (p : ℝ) ^ 2 := by rw [h1, h2]
  have hB : (coefficientBound p : ℝ) < 21 * q + 1 := by
    unfold coefficientBound
    exact Nat.ceil_lt_add_one (by positivity)
  have hbase : ((2 * coefficientBound p + 1 : ℕ) : ℝ) ≤ 45 * q := by
    push_cast; nlinarith
  calc (((2 * coefficientBound p + 1) ^ 8 : ℕ) : ℝ) = (((2 * coefficientBound p + 1 : ℕ) : ℝ)) ^ 8 := by
        push_cast; ring
    _ ≤ (45 * q) ^ 8 := by
        apply pow_le_pow_left₀ (by positivity) hbase
    _ = 45 ^ 8 * (p : ℝ) ^ 2 := by rw [mul_pow, hq8]

theorem generator_box_card (p : ℕ) :
    let B : ℤ := 20 * ⌈Real.sqrt p⌉
    ((Finset.Icc (-B) B).product (Finset.Icc (-B) B)).card = (2 * B + 1).toNat ^ 2 := by
  intro B
  rw [show (Finset.Icc (-B) B).product (Finset.Icc (-B) B) = Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B from rfl, Finset.card_product, Int.card_Icc]
  have : B + 1 - -B = 2 * B + 1 := by ring
  rw [this, sq]

end RamanujanLiftTower136.Tower.BX136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ p : ℕ, (coordinateBox p).card = (2 * coefficientBound p + 1) ^ 8) ∧
    (∀ p : ℕ, 1 ≤ p → ((coordinateBox p).card : ℝ) ≤ 45 ^ 8 * (p : ℝ) ^ 2) ∧
    (∀ p : ℕ,
      ((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
        (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).card =
        (2 * (20 * ⌈Real.sqrt p⌉) + 1).toNat ^ 2) :=
  ⟨RamanujanLiftTower136.Tower.BX136.box_card, RamanujanLiftTower136.Tower.BX136.box_card_le,
    fun p => RamanujanLiftTower136.Tower.BX136.generator_box_card p⟩
