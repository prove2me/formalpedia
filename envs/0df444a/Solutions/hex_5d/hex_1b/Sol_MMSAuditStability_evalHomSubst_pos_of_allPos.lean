-- Prove2me | solution 1 for MMSAuditStability.evalHomSubst_pos_of_allPos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:29:56.280028+00:00
-- url     : https://prove2.me/submissions/ec7e104c-af2b-4421-ab9f-04b379d4fefd

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_b0.hex_7d.Thm_MMSAuditStability_evalHom_pos_of_allPos
import Theorems.hex_62.hex_60.Thm_MMSAuditStability_evalHom_toHomSubst
import Theorems.hex_82.hex_3f.Thm_MMSAuditStability_length_toHomSubst

open MMSAuditStability

theorem solution (A1 B1 A2 B2 : Int) (d : Nat) (p : List Int)
    (h : allPos (toHomSubst A1 B1 A2 B2 d p) = true)
    (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    0 < evalHomSubst (A1 * x + B1 * y) (A2 * x + B2 * y) d p := by
  rw [← evalHom_toHomSubst x y A1 B1 A2 B2 d p]
  have hne : toHomSubst A1 B1 A2 B2 d p ≠ [] := by
    intro hempty
    have hlen := length_toHomSubst A1 B1 A2 B2 d p
    rw [hempty] at hlen; cases hlen
  exact evalHom_pos_of_allPos x y hx hy hxy _ hne h
