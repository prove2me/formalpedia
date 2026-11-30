-- Prove2me | solution 1 for Auto.aux_phiThreeBC.F_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:52:11.020839+00:00
-- url     : https://prove2.me/submissions/0c81881f-f836-4f8a-bca6-6b2fdc31ee1b

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m ≤ 3) (x : ℝ) : ‖iteratedDeriv m (F b) x‖ ≤ C_uniPair := by
  have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  have hFsupp : Function.support (F b) ⊆ Set.Icc (-1 : ℝ) 1 := hwin.2.2.1
  have hFtsupp : tsupport (F b) ⊆ Set.Icc (-1 : ℝ) 1 :=
    closure_minimal hFsupp isClosed_Icc
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · exact hwin.2.2.2.2 x hx m (by simpa [N_uniPair] using hm)
  · have hderivSupp : Function.support (iteratedDeriv m (F b)) ⊆ Set.Icc (-1 : ℝ) 1 :=
      (subset_tsupport _).trans
        ((Auto.aux_tsupport_iteratedDeriv_subset (F b) m).trans
          hFtsupp)
    have hzero : iteratedDeriv m (F b) x = 0 := by
      apply Function.notMem_support.mp
      intro hsupp
      exact hx (hderivSupp hsupp)
    rw [hzero, norm_zero]
    norm_num [C_uniPair]
end Auto.aux_phiThreeBC
