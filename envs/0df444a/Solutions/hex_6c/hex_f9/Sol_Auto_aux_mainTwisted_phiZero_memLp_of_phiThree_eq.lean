-- Prove2me | solution 1 for Auto.aux_mainTwisted_phiZero_memLp_of_phiThree_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:53:31.105049+00:00
-- url     : https://prove2.me/submissions/f1126623-c4f0-46b1-ae29-51cb22d611f6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_fa.hex_18.Thm_Auto_aux_mainTwisted_memLp_of_const_oneRescaled
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_d4.hex_c3.Thm_Auto_phiThreeSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ)
    (heq : windowBasedBumpFunctions.phiThree b k =
      fun x ↦ (2 : ℝ) ^ k * aux_oneRescaled ((2 : ℝ) ^ (-k))
        (windowBasedBumpFunctions.phiZero b k) x) :
    MemLp (windowBasedBumpFunctions.phiZero b k) 2 volume := by
  have hthree : MemLp (windowBasedBumpFunctions.phiThree b k) 2 volume := by
    let p := phiThreeSchwartz b k
    have hp : MemLp (fun x ↦ p x) 2 volume := p.memLp 2
    convert hp using 1
    funext x
    exact (phiThreeSchwartz_apply b k x).symm
  exact aux_mainTwisted_memLp_of_const_oneRescaled hthree (by positivity) (by positivity) heq
end Auto
