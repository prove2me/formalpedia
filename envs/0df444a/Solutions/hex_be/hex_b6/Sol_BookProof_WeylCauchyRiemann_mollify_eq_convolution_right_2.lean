-- Prove2me | solution 2 for BookProof.WeylCauchyRiemann.mollify_eq_convolution_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:11:22.617553+00:00
-- url     : https://prove2.me/submissions/4291bc38-716e-463f-bb9f-84682a7bc9cb

-- Generated from ChapterWeylCauchyRiemann.lean — theorem BookProof.WeylCauchyRiemann.mollify_eq_convolution_right
import Definitions.hex_fc.hex_a4.Def_ChapterRadialMollifier
import Mathlib
import Definitions.hex_70.hex_e0.Def_ChapterWeylCauchyRiemann
open BookProof.WeylCauchyRiemann



open MeasureTheory Metric Set Filter Complex BookProof.RadialMollifier
open scoped Convolution Topology ContDiff

noncomputable section
theorem solution (F : ℂ → ℂ) (χ : ℂ → ℝ) :
    mollify F χ = F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] χ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
