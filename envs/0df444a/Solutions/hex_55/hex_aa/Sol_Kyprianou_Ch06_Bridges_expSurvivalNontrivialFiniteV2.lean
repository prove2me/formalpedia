-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalNontrivialFiniteV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:56:50.652105+00:00
-- url     : https://prove2.me/submissions/2bf8baa9-541b-4040-a726-34e6d3d9936c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_68.hex_f3.Thm_Kyprianou_Ch06_firstMarkedPoissonPointArrivalAndIndependence
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    (q : Real) (hq : 0 ≤ q) (s : NNReal) :
    ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ 0 ∧
    ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ ⊤ ∧
    ENNReal.ofReal (Real.exp (-(q * (s : Real)))) < ⊤ ∧
    0 < ENNReal.ofReal (Real.exp (-(q * (s : Real)))) := by
  have hq_nn : 0 ≤ q * (s : Real) := by
    apply mul_nonneg hq
    exact NNReal.coe_nonneg s
  have hexp_pos : 0 < Real.exp (-(q * (s : Real))) := Real.exp_pos _
  have hexp_ne : Real.exp (-(q * (s : Real))) ≠ 0 := ne_of_gt hexp_pos
  have hpos : 0 < ENNReal.ofReal (Real.exp (-(q * (s : Real)))) := by
    rw [ENNReal.ofReal_pos]
    exact hexp_pos
  have hne0 : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ 0 := ne_of_gt hpos
  have hne_top : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hlt_top : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) < ⊤ := by
    rw [lt_top_iff_ne_top]
    exact hne_top
  have hpos' : 0 < ENNReal.ofReal (Real.exp (-(q * (s : Real)))) := hpos
  have hne0' : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ 0 := hne0
  have hne_top' : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ ⊤ := hne_top
  have hlt_top' : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) < ⊤ := hlt_top
  have hq_nn' : 0 ≤ q * (s : Real) := hq_nn
  have hexp_pos' : 0 < Real.exp (-(q * (s : Real))) := hexp_pos
  have hle0 : 0 ≤ ENNReal.ofReal (Real.exp (-(q * (s : Real)))) := le_of_lt hpos
  have hle0b : 0 ≤ ENNReal.ofReal (Real.exp (-(q * (s : Real)))) := le_of_lt hpos'
  have hfin : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ ⊤ := hne_top
  have hfinb : ENNReal.ofReal (Real.exp (-(q * (s : Real)))) < ⊤ := hlt_top
  have hnn : 0 ≤ (s : Real) := NNReal.coe_nonneg s
  have hnnb : 0 ≤ q * (s : Real) := hq_nn
  exact ⟨hne0', hne_top', hlt_top', hpos'⟩
