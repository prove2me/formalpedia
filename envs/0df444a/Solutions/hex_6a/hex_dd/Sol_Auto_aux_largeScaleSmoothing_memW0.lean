-- Prove2me | solution 1 for Auto.aux_largeScaleSmoothing_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:08.033128+00:00
-- url     : https://prove2.me/submissions/c8567023-b84d-4616-9117-b93769fb4c1f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (M : RealPlane → ℝ) (hM : MemW0 M)
    {t : ℝ} (ht : 0 < t) : MemW0 (aux_largeScaleSmoothing M t) := by
  have hphi : MemW0 (standardBumpRescale t) := aux_standardBumpRescale_memW0 ht
  have hconv := aux_memW0_convolutionAlong M hM (standardBumpRescale t) hphi (1, 1)
  change MemW0 (fun v : RealPlane => ∫ q : ℝ,
    M (v.1 - q, v.2 - q) * standardBumpRescale t q)
  convert hconv using 1
  funext v
  rcases v with ⟨v₀, v₁⟩
  simp [smul_eq_mul, sub_eq_add_neg]
end Auto
