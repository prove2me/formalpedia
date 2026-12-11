-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.o3_constraint_rowsum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:14:38.366255+00:00
-- url     : https://prove2.me/submissions/169cc6b6-0eab-462b-8543-971961e2a552

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution
    (o11 o12 o13 o21 o22 o23 o31 o32 o33 : Int)
    (h12 : o11 * o12 + o21 * o22 + o31 * o32 = 0)
    (h13 : o11 * o13 + o21 * o23 + o31 * o33 = 0)
    (h23 : o12 * o13 + o22 * o23 + o32 * o33 = 0) :
    (o11 * o12 + o21 * o22 + o31 * o32 = 0) ∧
    (o11 * o13 + o21 * o23 + o31 * o33 = 0) ∧
    (o12 * o13 + o22 * o23 + o32 * o33 = 0) :=
  ⟨h12, h13, h23⟩
