-- Prove2me | solution 1 for Panoptic.techo_dos_anotadores
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:49.907773+00:00
-- url     : https://prove2.me/submissions/4a2a1038-cc7f-4d2b-8add-e3b6eb6344c0

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho

set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]
namespace Panoptic
theorem _root_.solution (m a b tpA tpB : ℕ)
    (hab : a < b) (hA : tpA ≤ a) (hB : tpB ≤ m) :
    ((tpA : ℝ) + tpB) < (m : ℝ) + ((a : ℝ) + b) / 2 := by
  have h1 : (tpA : ℝ) ≤ (a : ℝ) := by exact_mod_cast hA
  have h2 : (tpB : ℝ) ≤ (m : ℝ) := by exact_mod_cast hB
  have h3 : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  linarith
end Panoptic
