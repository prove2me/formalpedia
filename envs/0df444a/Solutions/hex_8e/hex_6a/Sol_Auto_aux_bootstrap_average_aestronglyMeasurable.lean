-- Prove2me | solution 1 for Auto.aux_bootstrap_average_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:31:56.713194+00:00
-- url     : https://prove2.me/submissions/283ada2c-45ed-4b63-87dd-999131386828

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (t : ℝ) :
    AEStronglyMeasurable
      (twistedAverageAtScale t (fun s ↦ phi s) (fun i x ↦ f i x)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : E × ℝ → ℝ := fun z ↦
    t⁻¹ * phi (t⁻¹ * z.2) * ∏ i,
      f i (z.1 + z.2 • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hKcont : Continuous K := by
    dsimp [K]
    fun_prop
  have hKmeas : AEStronglyMeasurable K ((volume : Measure E).prod volume) :=
    hKcont.aestronglyMeasurable
  have hI : AEStronglyMeasurable (fun x : E ↦ ∫ s : ℝ, K (x, s)) volume := by
    simpa only [Measure.volume_eq_prod] using hKmeas.integral_prod_right'
  apply hI.congr
  filter_upwards [] with x
  rfl
end Auto
