-- Prove2me | solution 1 for LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.orthogonalFamily_itoRange
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:12:15.055972+00:00
-- url     : https://prove2.me/submissions/de835754-c7e5-46d8-9e5e-b7a515f9846d

import Definitions.hex_2e.hex_19.Def_SourceProof_6c3d71b7c655311c8008106f

import Definitions.hex_a7.hex_ff.Def_LevyStochCalc_Brownian_CrossOrthogonalityDirectCross_F000
import Definitions.hex_dd.hex_da.Def_LevyStochCalc_Brownian_CrossOrthogonalityDirectCross_F001
import Definitions.hex_f6.hex_3a.Def_LevyStochCalc_Brownian_CrossOrthogonalityLimit_F000
import Definitions.hex_11.hex_c6.Def_LevyStochCalc_Brownian_CrossOrthogonalityLimit_F001
import Definitions.hex_bf.hex_a9.Def_LevyStochCalc_Brownian_CrossOrthogonalityLimit_F002
import Definitions.hex_c6.hex_09.Def_LevyStochCalc_Brownian_ItoRange_F001
import Definitions.hex_23.hex_fb.Def_LevyStochCalc_Brownian_ItoRange_F002
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The closed range of the multidimensional Brownian Itô integral

The multidimensional Itô integral is the sum over the coordinates of the scalar integrals, so its
range in `L²` is the supremum of the scalar ranges. Those are closed, and orthogonal to one
another, so the supremum is closed: a point of its closure is the sum of its orthogonal
projections, each of which lies in the corresponding scalar range. The orthogonal decomposition
along the supremum then represents every square-integrable weight of mean zero, measurable before
the horizon, as a sum of coordinate Itô integrals, given the separation hypothesis.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion

open LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

section Range

variable (W : MultidimBrownianMotion P d) {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
  (hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ)

theorem _root_.solution (hT : 0 < T) :
    OrthogonalFamily ℝ
      (fun i : Fin d => (itoRange (W.W i) (hcoord i) hT : Submodule ℝ (Lp ℝ 2 P)))
      (fun i => (itoRange (W.W i) (hcoord i) hT).subtypeₗᵢ) := by
  first
  | exact Prove2MeSourceProof.h_6c3d71b7c655311c8008106f
  | apply Prove2MeSourceProof.h_6c3d71b7c655311c8008106f <;> assumption

