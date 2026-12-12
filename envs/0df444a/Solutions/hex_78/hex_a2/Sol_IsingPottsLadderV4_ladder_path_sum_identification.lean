-- Prove2me | solution 1 for IsingPottsLadderV4.ladder_path_sum_identification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:48:08.88762+00:00
-- url     : https://prove2.me/submissions/d1c6080b-699c-47a8-8782-99b6e9b42ee5

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_0d.hex_86.Thm_IsingPottsLadderV4_ladder_transferPow_eq_mat4ApplyPow
import Theorems.hex_44.hex_79.Thm_IsingPottsLadderV4_listSum_scale
import Theorems.hex_d8.hex_73.Thm_IsingPottsLadderV4_microscopic_tail_sum_eq_transferPow

open IsingPottsLadderV4

theorem solution (K : Fin 4 → Fin 4 → Int) (f g : Fin 4 → Int) (n : Nat) :
    microscopicOpenPathSum fin4States K f g n =
      f 0 * mat4ApplyPow K g n 0 + f 1 * mat4ApplyPow K g n 1 +
      f 2 * mat4ApplyPow K g n 2 + f 3 * mat4ApplyPow K g n 3 := by
  unfold microscopicOpenPathSum
  have hterm : ∀ s0 : Fin 4,
      listSum (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories fin4States n) =
      f s0 * mat4ApplyPow K g n s0 := by
    intro s0
    have heq : (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail) =
        (fun tail => f s0 * (g (finalSpin s0 tail) * edgeWeightProd K s0 tail)) :=
      funext (fun _ => by grind)
    rw [heq, listSum_scale, microscopic_tail_sum_eq_transferPow, ladder_transferPow_eq_mat4ApplyPow]
  have hfun : (fun s0 => listSum (fun tail => f s0 * g (finalSpin s0 tail) * edgeWeightProd K s0 tail)
      (allHistories fin4States n)) = (fun s0 => f s0 * mat4ApplyPow K g n s0) := funext hterm
  rw [hfun]
  simp only [fin4States, listSum]
  omega
