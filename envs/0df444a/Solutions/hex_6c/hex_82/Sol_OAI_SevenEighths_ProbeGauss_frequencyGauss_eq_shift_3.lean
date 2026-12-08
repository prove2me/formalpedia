-- Prove2me | solution 3 for OAI.SevenEighths.ProbeGauss.frequencyGauss_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:09:29.366538+00:00
-- url     : https://prove2.me/submissions/d9a5a850-c98f-4a54-ae78-4afd3c823a79

import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_d5.hex_40.Def_OAI_NumberTheory_DirichletL_Detector_Gauss
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.ProbeGauss
open scoped BigOperators Classical
noncomputable section
theorem solution {F : Type*} [Field F] [Fintype F]
    (ξ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : F) :
    frequencyGauss ξ ψ h = gaussSum ξ (ψ.mulShift h) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold frequencyGauss; try unfold gaussSum; try unfold mulShift; first | rfl | ring | abel | norm_num | simp_all | grind)
