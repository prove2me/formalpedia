-- Prove2me | solution 1 for DeGiorgi.moserRegPow_sq_le_rpow_of_nonneg_le_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:51.471161+00:00
-- url     : https://prove2.me/submissions/bafddacd-e315-497c-9603-9b2fd421d745

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
import Theorems.hex_64.hex_37.Thm_DeGiorgi_moserRegPow_nonneg_of_nonneg_le_N
import Theorems.hex_96.hex_d0.Thm_DeGiorgi_moserRegPow_le_rpow_of_nonneg_le_N

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hp : 1 < p) :
    moserRegPow ε N p t ^ 2 ≤ (ε + t) ^ p := by
  have hp0 : 0 < p := by linarith
  have hle : moserRegPow ε N p t ≤ (ε + t) ^ (p / 2) :=
    moserRegPow_le_rpow_of_nonneg_le_N hε hN ht0 htN hp0
  have hnn : 0 ≤ moserRegPow ε N p t :=
    moserRegPow_nonneg_of_nonneg_le_N hε hN ht0 htN (by linarith)
  have hbase : 0 ≤ ε + t := by linarith
  calc moserRegPow ε N p t ^ 2
      ≤ ((ε + t) ^ (p / 2)) ^ 2 := sq_le_sq' (by linarith) hle
    _ = (ε + t) ^ p := by
        rw [← Real.rpow_natCast ((ε + t) ^ (p / 2)) 2, ← Real.rpow_mul hbase]
        congr 1; ring
end DeGiorgi
