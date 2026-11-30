-- Prove2me | solution 1 for Auto.aux_diagonalBand_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:56:00.972125+00:00
-- url     : https://prove2.me/submissions/8837414f-e982-4daa-9728-8c1c7e4bb841

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_19.hex_e9.Thm_Auto_reduction_scale_conditions
public import Theorems.hex_9b.hex_bd.Thm_Auto_liftPlaneKernel_memW0
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ) (j : ℤ) :
    MemW0 (aux_diagonalBandSequence D h j) := by
  rcases reduction_scale_conditions D h j with ⟨hlow, hupper, _, _, _⟩
  have hphi : MemW0 (fun q : ℝ =>
      standardBumpRescale (rhoLowerScale D.a h j) q -
        standardBumpRescale (rhoUpperScale D.a h j) q) :=
    aux_memW0_sub (aux_standardBumpRescale_memW0 hlow)
      (aux_standardBumpRescale_memW0 hupper)
  have hconv := aux_memW0_convolutionAlong (D.kernel j) (D.kernel_memW0 j)
    (fun q : ℝ => standardBumpRescale (rhoLowerScale D.a h j) q -
      standardBumpRescale (rhoUpperScale D.a h j) q) hphi (1, 1)
  apply liftPlaneKernel_memW0
  change MemW0 (fun v : RealPlane => ∫ q : ℝ,
    D.kernel j (v.1 - q, v.2 - q) *
      (standardBumpRescale (rhoLowerScale D.a h j) q -
        standardBumpRescale (rhoUpperScale D.a h j) q))
  convert hconv using 1
  funext v
  rcases v with ⟨v₀, v₁⟩
  simp [smul_eq_mul, sub_eq_add_neg]
end Auto
