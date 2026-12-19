-- Prove2me | solution 1 for CVQKD.SecondSimplification.densityIntegral_fubini
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:28.61003+00:00
-- url     : https://prove2.me/submissions/bd446d23-3958-4fea-a583-f7a63b121f32

import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section

/-! Ordinary Bochner integration in the completed, genuine Hermitian trace
norm. The existing total positive integral is identified only on its proved
integrable positive domain; its exceptional-input convention is unchanged. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

theorem solution [SFinite μ]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → HermitianTC H}
    (hf : Integrable f (μ.prod ν)) (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    densityIntegral f (μ.prod ν) =
      densityIntegral (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  have hpa := ae_ae_of_ae_prod hp
  have he : (fun x => ∫ y, f (x,y) ∂ν) =ᵐ[μ]
      (fun x => densityIntegral (fun y => f (x,y)) ν) := by
    filter_upwards [hf.prod_right_ae, hpa] with x hx hpx
    exact (densityIntegral_eq_bochner hx hpx).symm
  have hi := hf.integral_prod_left.congr he
  have hpos : ∀ᵐ x ∂μ, Positive (densityIntegral (fun y => f (x,y)) ν) := by
    filter_upwards [hf.prod_right_ae, hpa] with x hx hpx
    exact densityIntegral_positive hx hpx
  rw [densityIntegral_eq_bochner hf hp, densityIntegral_eq_bochner hi hpos,
    integral_prod f hf]
  exact integral_congr_ae he
