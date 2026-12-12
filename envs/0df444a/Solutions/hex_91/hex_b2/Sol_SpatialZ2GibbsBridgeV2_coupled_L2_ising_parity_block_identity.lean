-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.coupled_L2_ising_parity_block_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:58:04.441574+00:00
-- url     : https://prove2.me/submissions/19248643-e4a6-435c-8186-500d16a8d6ef

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_39.hex_00.Thm_SpatialZ2GibbsBridgeV2_mul_pair_swap

open SpatialZ2GibbsBridgeV2

theorem solution (a b g : Int) :
    let Kt := dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)
    let g2 := g * g
    let g4 := g2 * g2
    let d_pp := (a * a + b * b) * g4
    let d_pm := a * a + b * b
    let off_e := 2 * a * b * g2
    let ev_o1 := (a * a - b * b) * g4
    let ev_o2 := a * a - b * b
    (dot 4 l2Ep1 (matVec 4 Kt l2Em1) = 0 ∧
     dot 4 l2Ep1 (matVec 4 Kt l2Em2) = 0 ∧
     dot 4 l2Ep2 (matVec 4 Kt l2Em1) = 0 ∧
     dot 4 l2Ep2 (matVec 4 Kt l2Em2) = 0) ∧
    (∀ i, i < 4 →
      matVec 4 Kt l2Ep1 i = d_pp * l2Ep1 i + off_e * l2Ep2 i ∧
      matVec 4 Kt l2Ep2 i = off_e * l2Ep1 i + d_pm * l2Ep2 i) ∧
    (∀ i, i < 4 →
      matVec 4 Kt l2Em1 i = ev_o1 * l2Em1 i ∧
      matVec 4 Kt l2Em2 i = ev_o2 * l2Em2 i) ∧
    (d_pp * d_pm - off_e * off_e = (a * a - b * b) * (a * a - b * b) * g4) := by
  dsimp only
  have hp_g4 : ∀ v : Int, (g * g) * v * (g * g) = v * ((g * g) * (g * g)) := by
    intro v
    rw [Int.mul_comm ((g * g) * v) (g * g), ← Int.mul_assoc (g * g) (g * g) v, Int.mul_comm ((g * g) * (g * g)) v]
  have hp_comm : ∀ v : Int, (g * g) * v = v * (g * g) := fun v => Int.mul_comm (g * g) v
  have htwo_eq : ∀ x y : Int, 2 * x * y * (g * g) = 2 * ((x * y) * (g * g)) := by
    intro x y; rw [Int.mul_assoc 2 x y, Int.mul_assoc 2 (x * y) (g * g)]
  have h1 : dot 4 l2Ep1 (matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Em1) = 0 ∧
      dot 4 l2Ep1 (matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Em2) = 0 ∧
      dot 4 l2Ep2 (matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Em1) = 0 ∧
      dot 4 l2Ep2 (matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Em2) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [dot, matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Em1]
      simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul, Int.mul_neg]
      rw [hp_g4 (a * a), hp_g4 (b * b)]
      omega
    · simp only [dot, matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Em2]
      simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul, Int.mul_neg]
      omega
    · simp only [dot, matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep2, l2Em1]
      simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
      omega
    · simp only [dot, matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep2, l2Em2]
      simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul, Int.mul_neg]
      omega
  have h2 : ∀ i, i < 4 →
      matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Ep1 i =
        ((a * a + b * b) * ((g * g) * (g * g))) * l2Ep1 i + (2 * a * b * (g * g)) * l2Ep2 i ∧
      matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Ep2 i =
        (2 * a * b * (g * g)) * l2Ep1 i + (a * a + b * b) * l2Ep2 i := by
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one]
        rw [hp_g4 (a * a), hp_g4 (b * b), Int.add_mul]
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one]
        rw [hp_comm (a * b), htwo_eq a b]; omega
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul]
        rw [htwo_eq a b]; omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul]
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul]
        rw [htwo_eq a b]; omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.one_mul]
        omega
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one]
        rw [hp_g4 (b * b), hp_g4 (a * a), Int.add_mul]; omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Ep1, l2Ep2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one]
        rw [hp_comm (a * b), htwo_eq a b]; omega
    · omega
  have h3 : ∀ i, i < 4 →
      matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Em1 i =
        ((a * a - b * b) * ((g * g) * (g * g))) * l2Em1 i ∧
      matVec 4 (dressedKernel (l2ClearedDressing g) (l2IsingKernel a b)) l2Em2 i =
        (a * a - b * b) * l2Em2 i := by
    intro i hi
    rcases i with _ | _ | _ | _ | i
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em1]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        rw [hp_g4 (a * a), hp_g4 (b * b), Int.sub_mul]; omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        omega
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em1]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        omega
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em1]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        omega
    · refine ⟨?_, ?_⟩
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em1]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        rw [hp_g4 (b * b), hp_g4 (a * a), Int.sub_mul]; omega
      · simp only [matVec, sumRange, dressedKernel, l2ClearedDressing, l2IsingKernel, l2Em2]
        simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg]
        omega
    · omega
  have h4 : ((a * a + b * b) * ((g * g) * (g * g))) * (a * a + b * b) -
      (2 * a * b * (g * g)) * (2 * a * b * (g * g)) =
      (a * a - b * b) * (a * a - b * b) * ((g * g) * (g * g)) := by
    have hsq1 : ((a * a + b * b) * ((g * g) * (g * g))) * (a * a + b * b) =
        ((a * a + b * b) * (a * a + b * b)) * ((g * g) * (g * g)) := by
      rw [Int.mul_assoc (a * a + b * b) ((g * g) * (g * g)) (a * a + b * b),
          Int.mul_comm ((g * g) * (g * g)) (a * a + b * b), ← Int.mul_assoc]
    have ho : (2 * a * b * (g * g)) * (2 * a * b * (g * g)) =
        4 * ((a * a) * (b * b)) * ((g * g) * (g * g)) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [mul_pair_swap (2 * a * b) (g * g) (2 * a * b) (g * g)]
      congr 1
      rw [Int.mul_assoc 2 a b, mul_pair_swap 2 (a * b) 2 (a * b), h22, mul_pair_swap a b a b]
    rw [hsq1, ho, ← Int.sub_mul]
    congr 1
    have hs1 : (a * a + b * b) * (a * a + b * b) = (a * a) * (a * a) + 2 * ((a * a) * (b * b)) + (b * b) * (b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b * b) (a * a)]; omega
    have hs2 : (a * a - b * b) * (a * a - b * b) = (a * a) * (a * a) - 2 * ((a * a) * (b * b)) + (b * b) * (b * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b * b) (a * a)]; omega
    rw [hs1, hs2]; omega
  exact ⟨h1, h2, h3, h4⟩
