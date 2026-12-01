-- Prove2me | solution 1 for Panoptic.pq_lt_pq_dup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:34.360646+00:00
-- url     : https://prove2.me/submissions/7539661b-389e-4b8d-a4f3-d6bdc7a38571

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Theorems.hex_2e.hex_87.Thm_Panoptic_pq_dup_iff

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s v : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (hv : pq s n fp fn < v) : pq s n fp fn < pq (s + v) (n + 1) fp fn :=
  (pq_dup_iff s v n fp fn hd).mpr hv
end Panoptic
