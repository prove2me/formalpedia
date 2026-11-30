-- Prove2me | solution 1 for Auto.aux_realConvolution_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:05:45.088192+00:00
-- url     : https://prove2.me/submissions/ef938f1c-eb58-469d-9fa4-779dbe09d38b

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (phi psi : ℝ → ℝ) (hphi : MemW0 phi)
    (hpsi : MemW0 psi) : MemW0 (realConvolution phi psi) := by
  change MemW0 (fun x : ℝ => ∫ q : ℝ, phi (x - q) * psi q)
  have h := aux_memW0_convolutionAlong phi hphi psi hpsi (1 : ℝ)
  simpa using h
end Auto
