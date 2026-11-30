-- Prove2me | solution 1 for Auto.aux_phiJ_p_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:31:55.504138+00:00
-- url     : https://prove2.me/submissions/786e1647-d459-4664-bced-4e4730093f58

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_33.hex_68.Thm_Auto_aux_phiJ_P_smooth__336861

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_phiJ_p Psi) := by
  exact Complex.reCLM.contDiff.comp (aux_phiJ_P_smooth Psi)
end Auto
