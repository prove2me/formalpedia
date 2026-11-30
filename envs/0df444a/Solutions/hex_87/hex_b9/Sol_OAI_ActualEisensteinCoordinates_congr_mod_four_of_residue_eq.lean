-- Prove2me | solution 1 for OAI.ActualEisensteinCoordinates.congr_mod_four_of_residue_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:34:34.104596+00:00
-- url     : https://prove2.me/submissions/ab62a96d-4e7c-4479-bf7b-1df6c8e7a09d

import Definitions.hex_3c.hex_d4.Def_OAI_NumberTheory_DirichletL_ChineseRemainder_AdditiveCharacters
import Definitions.hex_af.hex_13.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinIdeals
import Definitions.hex_16.hex_23.Def_OAI_NumberTheory_DirichletL_Cusp_MatrixPhases
import Theorems.hex_d0.hex_a3.Thm_OAI_ActualEisensteinCoordinates_eval_congr_mod_four
import Theorems.hex_bc.hex_74.Thm_OAI_ActualEisensteinCoordinates_eval_coords

set_option autoImplicit false
open OAI
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
noncomputable section
open OAI.ActualEisensteinCoordinates
namespace OAI.ActualEisensteinCoordinates
theorem _root_.solution {x y : O}
    (h : residue x = residue y) : ∃ z : O, x-y = 4*z := by
  rw [←eval_coords x, ←eval_coords y]
  apply eval_congr_mod_four
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
end OAI.ActualEisensteinCoordinates
