-- Prove2me | solution 1 for LevyStochCalc.BSDEJ.Solves.energy_le_of_biSup
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T01:59:54.032561+00:00
-- url     : https://prove2.me/submissions/f3157431-1fa4-4b25-999e-7ecfa5a94774

import Mathlib
import Definitions.hex_82.hex_bb.Def_SourceProof_8bb8c09ab790bf7a224b8ffd

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Energy and pointwise bounds behind the Picard contraction

The energy of a process on a horizon is at most the length of the horizon times its `S²`
seminorm, the energy of a difference of two processes is finite when both energies are, and
freezing a process at the horizon leaves its energy there unchanged. At almost every time of the
horizon, twice the pairing of a process against the difference of two evaluations of a Lipschitz
generator is at most `β / 2` times the second moment of the process plus `6 L² / β` times the
sample energy density of the differenced arguments, and the real-variable core turns a weighted
energy dominated by such a pairing into a contraction by the factor `6 L² / β`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.BSDEJ.Solves

universe u v w

section Energies

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ}

theorem _root_.solution {Y : ℝ → Ω → ℝ} :
    Brownian.Ito.energy P T (fun ω s => Y s ω)
      ≤ ENNReal.ofReal T * ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P := by
  first
  | exact Prove2MeSourceProof.h_8bb8c09ab790bf7a224b8ffd
  | apply Prove2MeSourceProof.h_8bb8c09ab790bf7a224b8ffd <;> assumption

