-- Prove2me | solution 1 for Octonion.moufang_middle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:40:38.946305+00:00
-- url     : https://prove2.me/submissions/d11fd82c-afb8-4b97-84ae-8d741ea5ef8a

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
attribute [local ext] Octonion.ext
attribute [local simp] Octonion.zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.neg_coords

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 6400000
namespace Octonion
theorem _root_.solution (a b c : Octonion) :
    mul (mul a b) (mul c a) = mul a (mul (mul b c) a) := by
  ext i; fin_cases i <;> simp [mul, Fin.isValue] <;> ring
end Octonion
