-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_0b_log_additive_antitone
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:35:52.40617+00:00
-- url     : https://prove2.me/submissions/628c4465-3857-4bd5-85d0-c436a296d874

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_18.hex_bb.Thm_Kyprianou_Ch10_Grey_branching_laplace_multiplicative
import Theorems.hex_f7.hex_ed.Thm_Kyprianou_Ch10_Draft_a3_0a_laplace_pos_le_one
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

/-- A3-0b: log-Laplace additivity / monotonicity / vanishing at 0.
Additivity is the A1(i) donor under `Real.log` of `ENNReal.toReal`;
monotonicity is antitonicity of `laplace` in `x` (`L(b) = L(a)·L(b-a) ≤ L(a)`);
`A(0) = 0` follows from additivity at `(0, 0)`. Bounds come from A3-0a. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) (t θ : Time) :
    (∀ (x y : Time),
      -Real.log (laplace Y (x + y) t θ).toReal =
        -Real.log (laplace Y x t θ).toReal + -Real.log (laplace Y y t θ).toReal) ∧
    Monotone (fun x : Time => -Real.log (laplace Y x t θ).toReal) ∧
    -Real.log (laplace Y 0 t θ).toReal = 0 := by
  have h0a := Draft.a3_0a_laplace_pos_le_one Y hB hM hCd hC
  have hpos : ∀ x : Time, 0 < laplace Y x t θ := fun x => (h0a.1 x t θ).1
  have hle : ∀ x : Time, laplace Y x t θ ≤ 1 := fun x => (h0a.1 x t θ).2
  have hposR : ∀ x : Time, 0 < (laplace Y x t θ).toReal := by
    intro x
    exact ENNReal.toReal_pos (hpos x).ne' ((hle x).trans_lt ENNReal.one_lt_top).ne
  have hleR : ∀ x : Time, (laplace Y x t θ).toReal ≤ 1 := by
    intro x
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (hle x)
    simpa using h
  have hadd : ∀ (x y : Time),
      -Real.log (laplace Y (x + y) t θ).toReal =
        -Real.log (laplace Y x t θ).toReal + -Real.log (laplace Y y t θ).toReal := by
    intro x y
    have hmul := branching_laplace_multiplicative Y hB t θ x y
    rw [hmul, ENNReal.toReal_mul, Real.log_mul (hposR x).ne' (hposR y).ne']
    ring
  refine ⟨hadd, ?_, ?_⟩
  · intro a b hab
    have hdecomp : laplace Y b t θ = laplace Y a t θ * laplace Y (b - a) t θ := by
      have h := branching_laplace_multiplicative Y hB t θ a (b - a)
      rwa [add_tsub_cancel_of_le hab] at h
    have hle' : (laplace Y b t θ).toReal ≤ (laplace Y a t θ).toReal := by
      rw [hdecomp, ENNReal.toReal_mul]
      calc (laplace Y a t θ).toReal * (laplace Y (b - a) t θ).toReal
          ≤ (laplace Y a t θ).toReal * 1 :=
            mul_le_mul_of_nonneg_left (hleR _) (hposR a).le
        _ = (laplace Y a t θ).toReal := mul_one _
    have hlog := (Real.log_le_log_iff (hposR b) (hposR a)).mpr hle'
    exact neg_le_neg hlog
  · have h := hadd 0 0
    simp only [add_zero] at h
    linarith
