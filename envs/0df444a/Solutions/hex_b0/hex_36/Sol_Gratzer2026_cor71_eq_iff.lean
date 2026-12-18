-- Prove2me | solution 1 for Gratzer2026.cor71_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:57:25.760968+00:00
-- url     : https://prove2.me/submissions/732388f4-ed78-48db-bdb6-1544dbdda2d4

import Theorems.hex_1e.hex_d2.Thm_Gratzer2026_main_eq_iff
import Theorems.hex_02.hex_5d.Thm_Gratzer2026_qd_eq_iff_cd_eq
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) :
    qd L = qd S ↔ ∀ x, x ∉ S → ∀ y : L, x ≤ y ∨ y ≤ x := by
  exact (qd_eq_iff_cd_eq L S).trans (main_eq_iff S hS)
