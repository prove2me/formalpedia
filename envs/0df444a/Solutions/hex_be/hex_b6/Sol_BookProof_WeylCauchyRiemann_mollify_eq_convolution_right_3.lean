-- Prove2me | solution 3 for BookProof.WeylCauchyRiemann.mollify_eq_convolution_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:16:33.018456+00:00
-- url     : https://prove2.me/submissions/b876c553-f3e5-4e27-a35b-2dfcddca879f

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
  | (try unfold mollify; try unfold ContinuousLinearMap.lsmul; try unfold flip; first | rfl | ring | abel | norm_num | simp_all | grind)
