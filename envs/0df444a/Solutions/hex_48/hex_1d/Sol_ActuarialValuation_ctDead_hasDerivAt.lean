-- Prove2me | solution 1 for ActuarialValuation.ctDead_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-12T19:17:27.000189+00:00
-- url     : https://prove2.me/submissions/5f8d7f88-3b27-487f-90e9-5f5d92186377

import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_f1.hex_51.Def_actuarial_ctAlive
import Definitions.hex_0f.hex_eb.Def_actuarial_ctDead

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open ActuarialValuation

theorem solution (mu t : ℝ) : HasDerivAt (ctDead mu) (mu*ctAlive mu t) t := by
  have hsub : HasDerivAt (fun x : ℝ => (0 : ℝ) - x) ((0 : ℝ) - 1) t := by
    exact (hasDerivAt_const t (0 : ℝ)).sub (hasDerivAt_id t)
  have hs := hsub.const_mul mu
  have hrate : mu * ((0 : ℝ) - 1) = -mu := by ring
  rw [hrate] at hs
  have hfun : (fun x : ℝ => mu * ((0 : ℝ) - x)) =
      (fun x : ℝ => (-mu) * x) := by
    funext x
    ring
  rw [hfun] at hs
  have hexp : HasDerivAt (fun x : ℝ => Real.exp ((-mu) * x))
      (Real.exp ((-mu) * t) * (-mu)) t :=
    (Real.hasDerivAt_exp _).comp t hs
  have hsurv : ctAlive mu = (fun x : ℝ => Real.exp ((-mu) * x)) := by
    funext x
    unfold ctAlive
    congr 1
  have halive : HasDerivAt (ctAlive mu) (-mu * ctAlive mu t) t := by
    rw [hsurv]
    have hmul : (-mu) * Real.exp ((-mu) * t) =
        Real.exp ((-mu) * t) * (-mu) := by ring
    rw [hmul]
    exact hexp
  have hdead := (hasDerivAt_const t (1 : ℝ)).sub halive
  have hzero : (0 : ℝ) - (-mu * ctAlive mu t) =
      mu * ctAlive mu t := by ring
  rw [hzero] at hdead
  have hfun_dead : ctDead mu = (fun x : ℝ => 1 - ctAlive mu x) := by
    funext x
    rfl
  rw [hfun_dead]
  exact hdead
