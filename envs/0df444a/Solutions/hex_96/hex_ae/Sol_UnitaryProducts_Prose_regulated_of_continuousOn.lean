-- Prove2me | solution 1 for UnitaryProducts.Prose.regulated_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:27:07.339433+00:00
-- url     : https://prove2.me/submissions/71712fd5-329e-4985-9e5f-e52ee1ab519c

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ}
    (hH : ContinuousOn H (Icc a b)) : Regulated H a b :=
  ⟨fun t ht ↦ ⟨H t, ((hH t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)).mono Ioi_subset_Ici_self⟩,
   fun t ht ↦ ⟨H t, ((hH t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE_of_mem ht)).mono Iio_subset_Iic_self⟩⟩
end UnitaryProducts.Prose
