-- Prove2me | solution 3 for Kyprianou.Ch01.naturalSigma_eq_natFiltr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:48:14.995993+00:00
-- url     : https://prove2.me/submissions/a4e1011a-55bb-4ee6-b580-91c0c53c6f2c

import Mathlib
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
import Definitions.hex_a8.hex_98.Def_PerfCorrMSQ_NaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Kyprianou.Ch01.naturalSigma X t = PerfCorrMSQ.natFiltr X t := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Kyprianou.Ch01.naturalSigma; try unfold PerfCorrMSQ.natFiltr; first | rfl | ring | abel | norm_num | simp_all | grind)
