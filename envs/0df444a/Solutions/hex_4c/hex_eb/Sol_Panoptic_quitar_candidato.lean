-- Prove2me | solution 1 for Panoptic.quitar_candidato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:05.133822+00:00
-- url     : https://prove2.me/submissions/c4ee5193-a6dd-47c5-a4f4-0bafaeb1a8c3

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
import Theorems.hex_f4.hex_20.Thm_Panoptic_pq_def


set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) :
    (s + p * j - p * j) / (den n fp fn + 1 / 2 - 1 / 2) = pq s n fp fn := by
  rw [pq_def]; ring_nf
end Panoptic
