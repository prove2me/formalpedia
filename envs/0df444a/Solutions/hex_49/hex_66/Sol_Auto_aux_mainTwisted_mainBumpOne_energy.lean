-- Prove2me | solution 1 for Auto.aux_mainTwisted_mainBumpOne_energy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:15:43.465903+00:00
-- url     : https://prove2.me/submissions/95bd0f33-38ef-4e85-95ba-d2c6ee7eff56

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_86.hex_9b.Thm_Auto_mainBumpOne

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution {n J : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (t : aux_scaleChain J) (hJ : 0 < J) :
    ∑ j : Fin J, (aux_mainTwisted_jumpNorm f.1 t j (fun x ↦ b.phi0 x)) ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  have h := mainBumpOne hn b.phi0 b.phi1 b.universalPair f J hJ t
  simpa only [aux_mainTwisted_jumpNorm, aux_jumpEnergy, twistedJumpEnergy] using h
end Auto
