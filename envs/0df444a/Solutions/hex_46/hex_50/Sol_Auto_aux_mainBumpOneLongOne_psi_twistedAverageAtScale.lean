-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_psi_twistedAverageAtScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:11.427946+00:00
-- url     : https://prove2.me/submissions/31e1859b-a5d4-4780-9ffb-bc6d25d925a3

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_da.hex_fa.Thm_Auto_aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul
public import Theorems.hex_71.hex_b9.Thm_Auto_aux_mainBumpOneLongOne_twistedAverageAtScale_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi0 phi1 : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (s : ℝ) (hs : s ≠ 0) :
    twistedAverageAtScale s (fun u => aux_mainBumpOneLongOne_psi phi0 phi1 u)
        (fun i x => f i x) =
      fun x => (2 * C_uniPair)⁻¹ *
        (twistedAverageAtScale s (fun u => phi0 u) (fun i x => f i x) x -
          twistedAverageAtScale s (fun u => phi1 u) (fun i x => f i x) x) := by
  rw [show (fun u => aux_mainBumpOneLongOne_psi phi0 phi1 u) =
      fun u => (2 * C_uniPair)⁻¹ * (phi0 u - phi1 u) by
        funext u
        simp [aux_mainBumpOneLongOne_psi, smul_apply]
    ]
  rw [aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul,
    aux_mainBumpOneLongOne_twistedAverageAtScale_sub phi0 phi1 f s hs]
  rfl
end Auto
