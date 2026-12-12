-- Prove2me | solution 1 for IsingPottsLadderV4.z2_arbitrary_field_path_identification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:44:04.084742+00:00
-- url     : https://prove2.me/submissions/20fffe4d-f860-48ff-81b7-7bfa173c120f

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_44.hex_79.Thm_IsingPottsLadderV4_listSum_scale
import Theorems.hex_d8.hex_73.Thm_IsingPottsLadderV4_microscopic_tail_sum_eq_transferPow
import Theorems.hex_a7.hex_ea.Thm_IsingPottsLadderV4_z2_transferPow_eq_mat2Pow

open IsingPottsLadderV4

theorem solution (K : Bool → Bool → Int) (f g : Bool → Int) (n : Nat) :
    let T : Mat2 := ⟨K false false, K false true, K true false, K true true⟩
    microscopicOpenPathSum [false, true] K f g n =
      mat2Quad (mat2Pow T n) (f false) (f true) (g false) (g true) ∧
    microscopicPeriodicPathSum [false, true] K n =
      mat2Tr (mat2Pow T (n + 1)) := by
  intro T
  have ⟨h0, h1⟩ := z2_transferPow_eq_mat2Pow K g n
  constructor
  · unfold microscopicOpenPathSum
    simp only [listSum]
    have hf0 : listSum (fun tail => f false * g (finalSpin false tail) * edgeWeightProd K false tail)
        (allHistories [false, true] n) =
        f false * transferPow [false, true] K g n false := by
      have heq : (fun tail => f false * g (finalSpin false tail) * edgeWeightProd K false tail) =
          (fun tail => f false * (g (finalSpin false tail) * edgeWeightProd K false tail)) :=
        funext (fun _ => by grind)
      rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow]
    have hf1 : listSum (fun tail => f true * g (finalSpin true tail) * edgeWeightProd K true tail)
        (allHistories [false, true] n) =
        f true * transferPow [false, true] K g n true := by
      have heq : (fun tail => f true * g (finalSpin true tail) * edgeWeightProd K true tail) =
          (fun tail => f true * (g (finalSpin true tail) * edgeWeightProd K true tail)) :=
        funext (fun _ => by grind)
      rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow]
    rw [hf0, hf1, h0, h1]
    dsimp only [mat2Quad, T]; grind
  · unfold microscopicPeriodicPathSum
    simp only [listSum]
    have hp0 : listSum (fun tail => edgeWeightProd K false tail * K (finalSpin false tail) false)
        (allHistories [false, true] n) =
        transferPow [false, true] K (fun s => K s false) n false := by
      have heq : (fun tail => edgeWeightProd K false tail * K (finalSpin false tail) false) =
          (fun tail => K (finalSpin false tail) false * edgeWeightProd K false tail) :=
        funext (fun _ => by grind)
      rw [heq]
      exact microscopic_tail_sum_eq_transferPow [false, true] K (fun s => K s false) n false
    have hp1 : listSum (fun tail => edgeWeightProd K true tail * K (finalSpin true tail) true)
        (allHistories [false, true] n) =
        transferPow [false, true] K (fun s => K s true) n true := by
      have heq : (fun tail => edgeWeightProd K true tail * K (finalSpin true tail) true) =
          (fun tail => K (finalSpin true tail) true * edgeWeightProd K true tail) :=
        funext (fun _ => by grind)
      rw [heq]
      exact microscopic_tail_sum_eq_transferPow [false, true] K (fun s => K s true) n true
    have ⟨hk0, _⟩ := z2_transferPow_eq_mat2Pow K (fun s => K s false) n
    have ⟨_, hk1⟩ := z2_transferPow_eq_mat2Pow K (fun s => K s true) n
    rw [hp0, hp1, hk0, hk1]
    -- Show `Tr(T * T^n) = Tr(T^n * T)` via explicit 2×2 matrix algebra
    have hpow_comm : mat2Tr (mat2Pow T (n + 1)) =
        (mat2Pow T n).m00 * T.m00 + (mat2Pow T n).m01 * T.m10 +
        (mat2Pow T n).m10 * T.m01 + (mat2Pow T n).m11 * T.m11 := by
      simp only [mat2Pow, mat2Mul, mat2Tr]; grind
    rw [hpow_comm]; dsimp only [T]; grind
