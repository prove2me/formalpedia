-- Prove2me | solution 2 for LevyStochCalc.BSDEJ.Solves.toReal_density_apply
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:18:44.336131+00:00
-- url     : https://prove2.me/submissions/fbacb46a-d9dc-4e03-8323-245fde50aafc

import Definitions.hex_8c.hex_12.Def_SourceProof_1ef3cd2b70d61f5d3e313bb1

import Definitions.hex_33.hex_58.Def_LevyStochCalc_BSDEJ_PicardContractionNorm_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The exponentially weighted norm of a triple

The exponentially weighted `L²` norm `wNorm` of a triple `(Y, Z, U)` over a horizon `[0, T]`
weights the squared value, the squared diffusion coordinates and the marked energy of the jump
integrand by `e^{βs}` and integrates them over the horizon and the sample space. Its integrand at
a sample point and a time is the pointwise energy density `density`; the norm is finite when the
value, the diffusion coordinates and the jump integrand have finite energy on the horizon, and it
is then the real integral over the horizon of the weighted sample energy density.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.BSDEJ.Solves

universe u v w

section Norm

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {d : ℕ}

variable {P : Measure Ω} {ν : Measure E} {β T : ℝ}

variable [SigmaFinite ν]

omit [MeasurableSpace Ω] [SigmaFinite ν] in

theorem _root_.solution {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)} {U : ℝ → Ω → E → ℝ}
    {ω : Ω} {s : ℝ} (hU : ∫⁻ e, (‖U s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ≠ ⊤) :
    (density ν Y Z U ω s).toReal
      = (Y s ω) ^ 2 + (∑ j, (Z s ω j) ^ 2) + (∫⁻ e, (‖U s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν).toReal := by
  first
  | exact Prove2MeSourceProof.h_1ef3cd2b70d61f5d3e313bb1
  | apply Prove2MeSourceProof.h_1ef3cd2b70d61f5d3e313bb1 <;> assumption

