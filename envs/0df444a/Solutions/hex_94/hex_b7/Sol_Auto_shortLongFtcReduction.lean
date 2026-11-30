-- Prove2me | solution 1 for Auto.shortLongFtcReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:13:38.204284+00:00
-- url     : https://prove2.me/submissions/2311fee9-02e8-4720-8f56-cd973401c2ca

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_72.hex_3b.Thm_Auto_aux_C_mainAuxOne_nonneg
public import Theorems.hex_72.hex_23.Thm_Auto_aux_shortLong_finish
public import Theorems.hex_ae.hex_0e.Thm_Auto_aux_shortLong_tBump_auxHyp
public import Theorems.hex_9a.hex_9f.Thm_Auto_aux_shortLong_local_finset_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (phi : SchwartzMap ℝ ℝ)
    (hTphi : aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_T (fun x : ℝ ↦ phi x)))
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J) (A : ℝ)
    (hApos : 0 < A) (hA : aux_dyadicVariationBound A (fun x ↦ phi x) f.1) :
    aux_variationBound (16 * C_mainAuxOne n + 2 * A) (fun x ↦ phi x) f.1 := by
  have _ := hJ
  obtain ⟨tau, htau, htauHyp⟩ := aux_shortLong_tBump_auxHyp phi hTphi
  apply aux_shortLong_finish hn phi f A hApos (aux_C_mainAuxOne_nonneg n) hA
  intro J hJ kappa hcard
  exact aux_shortLong_local_finset_bound hn phi f tau htau htauHyp J hJ kappa hcard
end Auto
