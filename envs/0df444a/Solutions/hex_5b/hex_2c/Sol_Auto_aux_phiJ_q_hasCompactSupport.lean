-- Prove2me | solution 1 for Auto.aux_phiJ_q_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:14.552901+00:00
-- url     : https://prove2.me/submissions/2ea3ba58-4864-46b3-8948-243b630bd645

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_4e.hex_1e.Thm_Auto_aux_phiJ_q_zero_outside

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (A K : Set ℝ) (theta p : ℝ → ℝ)
    (hKcompact : IsCompact K) (hAK : A ⊆ K)
    (htheta_zero : ∀ x ∉ K, theta x = 0)
    (hp_off : ∀ x ∉ A, p x = 0) :
    HasCompactSupport (aux_phiJ_q theta p) := by
  exact HasCompactSupport.intro hKcompact
    (aux_phiJ_q_zero_outside A K theta p hAK htheta_zero hp_off)
end Auto
