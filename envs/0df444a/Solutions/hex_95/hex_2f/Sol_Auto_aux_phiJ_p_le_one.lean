-- Prove2me | solution 1 for Auto.aux_phiJ_p_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:59.97379+00:00
-- url     : https://prove2.me/submissions/ed704dcb-d89a-4a3d-a47a-13e8c74892d1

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
theorem _root_.solution (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (aux_phiJ_P Psi) xi‖ ≤ 1)
    (xi : ℝ) : aux_phiJ_p Psi xi ≤ 1 := by
  have h := hderiv 0 (by omega) xi
  rw [iteratedDeriv_zero] at h
  exact (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans h
end Auto
