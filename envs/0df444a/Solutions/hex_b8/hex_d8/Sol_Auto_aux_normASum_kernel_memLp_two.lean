-- Prove2me | solution 1 for Auto.aux_normASum_kernel_memLp_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:37:20.234317+00:00
-- url     : https://prove2.me/submissions/b979585b-1554-438e-89f3-a88daf785e88

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_13.hex_e4.Thm_Auto_aux_normASum_kernel_memW0
public import Theorems.hex_97.hex_52.Thm_Auto_MemW0_aux_comp_continuousLinearEquiv_between_of_integrable_radius
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_4d.hex_ee.Thm_Auto_aux_finAdd_measurePreserving
public import Theorems.hex_f9.hex_33.Thm_P2M_Auto_aux_integrable_wienerEnvelope_of_integrable__1e1fced5a7d3


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    MemLp (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦
      ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let K : E × E1 → ℝ := fun uv ↦
    ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  let : Measure.IsAddHaarMeasure (volume : Measure (E × E1)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E1))
    infer_instance
  have hK : MemW0 K := by
    simpa [K] using aux_normASum_kernel_memW0 hn f
  let ed : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E × E1 :=
    EuclideanSpace.finAddEquivProd
  have hEd : MemW0 (K ∘ ed) := by
    apply hK.aux_comp_continuousLinearEquiv_between_of_integrable_radius ed
    exact aux_integrable_wienerEnvelope_of_integrable' hK.1 zero_lt_one
      (norm_nonneg _) hK.2
  have hEd2 : MemLp (K ∘ ed) 2 volume := hEd.memLp (by norm_num)
  have hmp : MeasurePreserving ed := by
    simpa [ed] using (aux_finAdd_measurePreserving n 1)
  have hmp_symm : MeasurePreserving ed.symm :=
    MeasurePreserving.symm ed.toHomeomorph.toMeasurableEquiv hmp
  have hK2 := hEd2.comp_measurePreserving hmp_symm
  simpa [K, ed, Function.comp_def] using hK2
end Auto
