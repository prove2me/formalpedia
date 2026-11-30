-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateProjectionCharacteristicV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:29:50.16519+00:00
-- url     : https://prove2.me/submissions/bdccf02e-dbb9-4b0d-a057-7373df8b7b72

import Theorems.hex_46.hex_24.Thm_Kyprianou_Ch05_nonnegativeLawCharacteristicFromRealAnchorV1
import Theorems.hex_bb.hex_ef.Thm_Kyprianou_Ch05_weightedPositivePushforwardFullIntegralV1
import Theorems.hex_57.hex_7b.Thm_Kyprianou_Ch05_bivariateProjectionLaplaceAnchorV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_6e.hex_41.Thm_Kyprianou_Ch05_weightedPositivePushforwardTruncatedV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : NNReal) (u : ℝ) :
    let q := fun z : ℝ × ℝ => a*z.1+b*z.2
    charFun (P.map (fun w => q (X t w,Y t w))) u =
      Complex.exp (((t : ℝ) : ℂ) *
        (∫ z in {z | 0 < q z}, (Complex.exp (Complex.I * ((u*q z : ℝ) : ℂ)) - 1) ∂Pi)
        + (((dX*a+dY*b)*(t : ℝ)*u : ℝ) : ℂ)*Complex.I) := by
  dsimp only
  let q : ℝ × ℝ → ℝ := fun z => a*z.1+b*z.2
  let W : Ω → ℝ := fun w => q (X t w,Y t w)
  have hq : Measurable q := by fun_prop
  have hX := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X h.1.1 t
  have hY := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y h.2.1.1 t
  have hm : AEMeasurable W P := hq.comp_aemeasurable (hX.prodMk hY)
  let M := P.map W
  letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hm
  have hM : M (Iio (0 : ℝ)) = 0 := by
    change P.map W (Iio 0) = 0
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iio]
    have hn : ∀ᵐ w ∂P, 0 ≤ W w := by
      filter_upwards [h.1.2,h.2.1.2] with w hw hv
      have hx : 0 ≤ X t w := by
        simpa [congrFun h.1.1.start_zero w] using hw (show (0 : NNReal) ≤ t from zero_le)
      have hy : 0 ≤ Y t w := by
        simpa [congrFun h.2.1.1.start_zero w] using hv (show (0 : NNReal) ≤ t from zero_le)
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simpa only [Set.preimage,Set.mem_Iio,not_le] using ae_iff.mp hn
  have hh := h
  obtain ⟨_,_,_,hdX,hdY,_,_,_,_,hs,hi,_⟩ := hh
  have hpos : ∀ᵐ z ∂Pi, 0 ≤ q z := by
    have hz : ∀ᵐ z ∂Pi, z ∈ (Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)) := by
      rw [ae_iff]
      exact hs
    filter_upwards [hz] with z hz
    exact add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hz.2)
  have hint := bivariateTruncatedProjectionIntegrableV1 Pi hs hi a b ha hb
  have htr := weightedPositivePushforwardTruncatedV1 Pi q hq hint
  have hd : 0 ≤ dX*a+dY*b := add_nonneg (mul_nonneg hdX ha) (mul_nonneg hdY hb)
  have ha' : ∀ r : ℝ, 0 < r → (∫ y, Complex.exp (-(r : ℂ) * (y : ℂ)) ∂M) =
      Complex.exp (-((t : ℝ) : ℂ) * (((dX*a+dY*b : ℝ) : ℂ) * (r : ℂ) +
        ∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-(r : ℂ) * (y : ℂ))) ∂(Pi.map q))) := by
    intro r hr
    rw [weightedPositivePushforwardFullIntegralV1 Pi q hq hpos
      (fun y => 1 - Complex.exp (-(r : ℂ) * (y : ℂ))) (by fun_prop) (by simp)]
    exact bivariateProjectionLaplaceAnchorV1 P X Y death η dX dY Pi h a b ha hb t r hr
  change charFun M u = _
  rw [nonnegativeLawCharacteristicFromRealAnchorV1 M hM (Pi.map q) htr _ hd t ha' u,
    weightedPositivePushforwardIntegralV1 Pi q hq
      (fun y => Complex.exp (Complex.I*((u*y : ℝ) : ℂ))-1) (by fun_prop)]
