-- Prove2me | solution 1 for Panoptic.quitar_le_pq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:02.381471+00:00
-- url     : https://prove2.me/submissions/f7c78d41-3e1d-4203-8dcd-7d2ced5fad49

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
import Theorems.hex_b2.hex_92.Thm_Panoptic_pq_quitar_iff

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s p j : ℝ) (n fp fn : ℕ) (hd : 1 / 2 < den n fp fn)
    (h : pq s n fp fn / 2 ≤ p * j) : pqQuitar s p j n fp fn ≤ pq s n fp fn := by
  rw [← not_lt]
  intro hc
  exact absurd ((pq_quitar_iff s p j n fp fn hd).mp hc) (not_lt.mpr h)
end Panoptic
