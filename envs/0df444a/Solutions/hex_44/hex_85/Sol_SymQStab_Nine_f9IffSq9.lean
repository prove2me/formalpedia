-- Prove2me | solution 1 for SymQStab.Nine.f9IffSq9
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T05:45:48.863464+00:00
-- url     : https://prove2.me/submissions/bd186d66-db6e-426a-98f8-6246c6b7c879

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_bd.hex_b4.Thm_SymQStab_Expect_add
import Theorems.hex_ff.hex_90.Thm_SymQStab_Expect_smul
import Theorems.hex_84.hex_55.Thm_SymQStab_Expect_sub
import Theorems.hex_9b.hex_74.Thm_SymQStab_Expect_const
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      (expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) ↔
      (expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ|) := by
  intro N f ρ
  have hpt : ∀ t : ℝ, F9 t = 256 * Sq 9 t - 1 := by
    intro t
    exact (SymQStab.Nine.f9Bridge t).symm
  have hmain : expect (fun x => F9 (noiseOp ρ f x)) =
      256 * expect (fun x => Sq 9 (noiseOp ρ f x)) - 1 := by
    have hfun : (fun x => F9 (noiseOp ρ f x)) = (fun x => 256 * Sq 9 (noiseOp ρ f x) - 1) := by
      funext x
      exact hpt (noiseOp ρ f x)
    rw [hfun]
    calc expect (fun x => 256 * Sq 9 (noiseOp ρ f x) - 1)
        = expect (fun x => 256 * Sq 9 (noiseOp ρ f x)) - expect (fun _ : Fin N → Bool => 1) :=
          SymQStab.Expect.sub N _ _
      _ = 256 * expect (fun x => Sq 9 (noiseOp ρ f x)) - 1 := by
          rw [SymQStab.Expect.smul, SymQStab.Expect.const]
  have hρ : F9 |ρ| = 256 * Sq 9 |ρ| - 1 := hpt |ρ|
  constructor
  · intro h
    rw [hmain, hρ] at h
    linarith
  · intro h
    rw [hmain, hρ]
    linarith
