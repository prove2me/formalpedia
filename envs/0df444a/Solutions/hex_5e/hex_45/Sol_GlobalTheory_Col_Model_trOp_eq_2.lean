-- Prove2me | solution 2 for GlobalTheory.Col.Model.trOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:18.747488+00:00
-- url     : https://prove2.me/submissions/8db97ba4-3700-43a6-b38e-e8cb96de6a11

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
theorem solution (h : PowerSeries R) : trOp p h = Algebra.trace (PowerSeries R) (Up R p) h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
