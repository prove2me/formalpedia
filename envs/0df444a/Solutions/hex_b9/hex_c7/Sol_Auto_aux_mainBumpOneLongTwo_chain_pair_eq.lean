-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongTwo_chain_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:46.597653+00:00
-- url     : https://prove2.me/submissions/5ee399c0-b649-4c7e-9edb-69f035855c8a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (a : ℤ → ℝ) (J : ℕ)
    (k : aux_dyadicChain J)
    (ha : ∀ j : Fin (J + 1), a (j : ℤ) = (2 : ℝ) ^ (k.1 j))
    (phi0 phi1 : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (j : Fin J) :
    eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume ^ 2 =
    eLpNorm
      (fun x ↦ twistedAverageAtScale (a (j : ℤ)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale (a ((j : ℤ) + 1)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x)
      2 volume ^ 2 := by
  rw [← ha j.castSucc, ← ha j.succ]
  congr 5
end Auto
