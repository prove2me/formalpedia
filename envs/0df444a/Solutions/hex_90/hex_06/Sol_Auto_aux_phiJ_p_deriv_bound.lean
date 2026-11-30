-- Prove2me | solution 1 for Auto.aux_phiJ_p_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:35:32.322138+00:00
-- url     : https://prove2.me/submissions/590d5f7e-960a-46a4-9f71-9202b84710e4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_64.hex_79.Thm_Auto_aux_phiJ_p_smooth
public import Theorems.hex_e6.hex_0a.Thm_Auto_aux_phiJ_P_eq_ofReal
public import Theorems.hex_bc.hex_a2.Thm_Auto_aux_gaussianBumpEstimate_iteratedDeriv_ofReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi u = Psi (Auto.aux_swapTwo u))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (aux_phiJ_P Psi) xi‖ ≤ 1)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    |iteratedDeriv m (aux_phiJ_p Psi) xi| ≤ 1 := by
  have hsmooth : ContDiff ℝ (m + 1) (aux_phiJ_p Psi) :=
    (aux_phiJ_p_smooth Psi).of_le
      (show (m + 1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
        exact WithTop.coe_le_coe.mpr le_top)
  have hreal := Auto.aux_gaussianBumpEstimate_iteratedDeriv_ofReal
    m (aux_phiJ_p Psi) hsmooth xi
  calc
    |iteratedDeriv m (aux_phiJ_p Psi) xi| =
        ‖((iteratedDeriv m (aux_phiJ_p Psi) xi : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖iteratedDeriv m (fun y : ℝ => (aux_phiJ_p Psi y : ℂ)) xi‖ := by rw [hreal]
    _ = ‖iteratedDeriv m (aux_phiJ_P Psi) xi‖ := by
      rw [aux_phiJ_P_eq_ofReal Psi hsym]
    _ ≤ 1 := hderiv m hm xi
end Auto
