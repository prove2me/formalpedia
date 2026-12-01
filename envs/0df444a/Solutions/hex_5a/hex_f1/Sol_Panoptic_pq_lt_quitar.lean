-- Prove2me | solution 1 for Panoptic.pq_lt_quitar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:50.332761+00:00
-- url     : https://prove2.me/submissions/8511cd09-702a-4018-98ab-7e3390a28908

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
import Theorems.hex_b2.hex_92.Thm_Panoptic_pq_quitar_iff

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 1 / 2 < den n fp fn)
    (h : p * j < pq s n fp fn / 2) : pq s n fp fn < pqQuitar s p j n fp fn :=
  (pq_quitar_iff s p j n fp fn hd).mpr h
end Panoptic
