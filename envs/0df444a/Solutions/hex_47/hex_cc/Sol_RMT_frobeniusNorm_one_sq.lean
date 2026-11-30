-- Prove2me | solution 1 for RMT.frobeniusNorm_one_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:05.051105+00:00
-- url     : https://prove2.me/submissions/f43f9276-a21d-4845-9090-95f57b65ed17

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_93.hex_4d.Thm_RMT_frobeniusNormSq_one
import Theorems.hex_bb.hex_01.Thm_HansonWright_frobeniusNorm_sq


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} :
    HansonWright.frobeniusNorm (1 : Matrix (Fin n) (Fin n) ℝ) ^ 2 = n := by
  rw [HansonWright.frobeniusNorm_sq, frobeniusNormSq_one]
end RMT
