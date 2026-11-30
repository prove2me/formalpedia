-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_prismForm_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:24.189125+00:00
-- url     : https://prove2.me/submissions/37d6f6e6-e9b6-48e9-92c4-f54265d7cd9d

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
theorem _root_.solution
    {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (M : MKernel 1)
    (F : Fin n → RealVector n → ℝ) :
    prismForm n 1 (by omega) hn (fun y => c * M y) F =
      c * prismForm n 1 (by omega) hn M F := by
  unfold prismForm prismBrascampLiebForm mToK
  simp_rw [integral_const_mul]
  rw [show (fun y : RealVector 1 × RealVector 1 =>
      ∫ x : RealVector (n - 1 + 1),
        (c * ∫ p : RealVector (1 - 1),
          M (mToKPoint 1 (by omega)
            (y.2 - y.1, Auto.coordinateSum y.1 +
              Auto.coordinateSum x) p)) *
          ∏ h : Fin 1 → Fin 2, ∏ i : Fin (n - 1 + 1),
            F (prismIndex (by omega) hn i)
              (prismPoint (by omega) hn y x h i)) =
      fun y => c * ∫ x : RealVector (n - 1 + 1),
        (∫ p : RealVector (1 - 1),
          M (mToKPoint 1 (by omega)
            (y.2 - y.1, Auto.coordinateSum y.1 +
              Auto.coordinateSum x) p)) *
          ∏ h : Fin 1 → Fin 2, ∏ i : Fin (n - 1 + 1),
            F (prismIndex (by omega) hn i)
              (prismPoint (by omega) hn y x h i) by
    funext y
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring]
  rw [integral_const_mul]
end Auto
