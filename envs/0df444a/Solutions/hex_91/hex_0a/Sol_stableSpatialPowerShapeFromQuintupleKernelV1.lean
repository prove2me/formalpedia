-- Prove2me | solution 1 for stableSpatialPowerShapeFromQuintupleKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:21:20.435941+00:00
-- url     : https://prove2.me/submissions/1df84565-5a88-4b4b-b3fd-fe805759b6c5

import Theorems.hex_0c.hex_f3.Thm_quintupleJumpRectangleSpatialMarginalV1
import Theorems.hex_08.hex_04.Thm_quintupleHeightKernelReplaceThreeDensitiesV1
import Theorems.hex_d0.hex_66.Thm_tripleSpatialCoordinatesChangeLebesgueKernelV1
import Theorems.hex_79.hex_e9.Thm_stableTripleSeparateRenewalAndJumpConstantsV1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (U D : Measure (NNReal × ℝ)) [SFinite D] (Pi : Measure ℝ) [SFinite Pi]
    (a b α C E J : ℝ) (hC : 0 < C) (hE : 0 < E) (hJ : 0 < J)
    (hUp : U.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (C*u^(a-1))))
    (hDown : D.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun d : ℝ => ENNReal.ofReal (E*d^(b-1))))
    (hJump : Pi.restrict (Ioi 0) = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun z : ℝ => ENNReal.ofReal (J*z^(-α-1))))
    (x : ℝ) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    (∫⁻ sh : NNReal × ℝ in {sh : NNReal × ℝ | 0 ≤ sh.2 ∧ sh.2 ≤ x},
      (∫⁻ td : NNReal × ℝ in {td : NNReal × ℝ | 0 ≤ td.2},
        (if x-sh.2 ∈ Ay ∧ x-sh.2+td.2 ∈ Av then
          Pi {z : ℝ | 0 < z-(x-sh.2+td.2) ∧ z-(x-sh.2+td.2) ∈ Au} else 0) ∂D) ∂U)
    = ENNReal.ofReal (C*E*J) *
      (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
        (∫⁻ v : ℝ in Av ∩ Ici y,
          (∫⁻ u : ℝ in Au ∩ Ioi 0,
            ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+α))) ∂volume) ∂volume) ∂volume) := by
  let P (h : ℝ) := ENNReal.ofReal (C*h^(a-1))
  let Q (d : ℝ) := ENNReal.ofReal (E*d^(b-1))
  let W (z : ℝ) := ENNReal.ofReal (J*z^(-α-1))
  have hP : Measurable P := by dsimp [P]; fun_prop
  have hQ : Measurable Q := by dsimp [Q]; fun_prop
  have hW : Measurable W := by dsimp [W]; fun_prop
  let K (z : ℝ × ℝ × ℝ) := P z.1*Q z.2.1*W z.2.2
  have hK : Measurable K := (hP.comp measurable_fst).mul
    (hQ.comp (measurable_fst.comp measurable_snd)) |>.mul
      (hW.comp (measurable_snd.comp measurable_snd))
  rw [quintupleJumpRectangleSpatialMarginalV1 U D Pi x Au Av Ay hu hv hy,hUp,hDown]
  rw [quintupleHeightKernelReplaceThreeDensitiesV1 Pi x Au Av Ay hu hv hy P Q W hP hQ hW hJump]
  rw [tripleSpatialCoordinatesChangeLebesgueKernelV1 x Au Av Ay hu hv hy K hK]
  exact stableTripleSeparateRenewalAndJumpConstantsV1 x a b α C E J hC hE hJ Au Av Ay hu hv hy
