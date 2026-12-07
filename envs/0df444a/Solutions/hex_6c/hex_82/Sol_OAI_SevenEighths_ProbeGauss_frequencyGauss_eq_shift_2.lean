-- Prove2me | solution 2 for OAI.SevenEighths.ProbeGauss.frequencyGauss_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:23:28.777765+00:00
-- url     : https://prove2.me/submissions/f615c09c-977e-4c8d-a660-ec7d17de0c09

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
