-- Prove2me | solution 3 for LgtRecoverabilityWilsonV2.cert_torus_3x2_gauss_plaquette_commutation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.683491+00:00
-- url     : https://prove2.me/submissions/915093ee-7833-4662-98fb-3e8e642761d4

import Mathlib
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution :
    (∀ vx : Fin 3, ∀ vy : Fin 2, ∀ px : Fin 3, ∀ py : Fin 2,
      parityBits 12 (torusStarMask 3 2 vx.val vy.val &&& torusPlaqMask 3 2 px.val py.val) = 0) ∧
    ((List.finRange 3).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusStarMask 3 2 x.val y.val) acc) 0 = 0) ∧
    ((List.finRange 3).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusPlaqMask 3 2 x.val y.val) acc) 0 = 0) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
