-- Prove2me | solution 1 for Panoptic.pq_quitar_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:03:05.272949+00:00
-- url     : https://prove2.me/submissions/bf3a8518-9a62-40f9-b000-4172864ff3d4

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
import Theorems.hex_f4.hex_20.Thm_Panoptic_pq_def


set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 1 / 2 < den n fp fn) :
    pq s n fp fn < pqQuitar s p j n fp fn ↔ p * j < pq s n fp fn / 2 := by
  have hd0 : (0 : ℝ) < den n fp fn := by linarith
  have hd2 : (0 : ℝ) < den n fp fn - 1 / 2 := by linarith
  unfold pqQuitar
  rw [pq_def, div_lt_div_iff₀ hd0 hd2, div_div,
      lt_div_iff₀ (by positivity : (0:ℝ) < den n fp fn * 2)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
end Panoptic
