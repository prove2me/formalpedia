-- Prove2me | solution 2 for FriedCrossing.Scale.derivLoss_eq_derivSplit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:45.241557+00:00
-- url     : https://prove2.me/submissions/3e8339b8-18a7-4e97-92c2-2ee1a8a17821

import Definitions.hex_b2.hex_f7.Def_B1s_fried_statement_defs_9_14
import Definitions.hex_ea.hex_6f.Def_B1s_resolvent_scale_9_11
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology ContinuousLinearMap Asymptotics
open FriedCrossing.Scale
universe u
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {S : BanachScale.{u}} (F : ResolventFamily S X)
theorem solution (a b : ℕ) (hab : b + 2 ≤ a) (x : X) :
    derivLoss F a b hab x = derivSplit F a b 1 hab x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
