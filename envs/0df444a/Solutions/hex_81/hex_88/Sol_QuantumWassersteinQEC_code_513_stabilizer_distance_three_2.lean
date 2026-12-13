-- Prove2me | solution 2 for QuantumWassersteinQEC.code_513_stabilizer_distance_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.231261+00:00
-- url     : https://prove2.me/submissions/d7fce74e-7496-46a9-8c78-ac3c8bf86e28

import Mathlib
import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
theorem solution :
    gens513.all (fun g1 => gens513.all (fun g2 => sympInner 5 g1.1 g1.2 g2.1 g2.2 == 0)) = true ∧
    (List.range 32).all (fun x =>
      (List.range 32).all (fun z =>
        let w := pauliWeight 5 x z
        if w == 1 || w == 2 then
          gens513.any (fun g => sympInner 5 x z g.1 g.2 == 1)
        else true)) = true := by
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
