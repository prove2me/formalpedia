-- Prove2me | solution 1 for Auto.aux_leftBumpOne_variationBound_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:52:29.26831+00:00
-- url     : https://prove2.me/submissions/84106df9-b517-4ae3-b161-143187d7b46b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a0.hex_53.Thm_Auto_aux_leftBumpOne_twistedAverageAtScale_neg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (A : ℝ) (phi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hA : aux_variationBound A phi f) :
    aux_variationBound A (-phi) f := by
  intro J hJ t
  calc
    aux_jumpEnergy (-phi) f J t = aux_jumpEnergy phi f J t := by
      unfold aux_jumpEnergy twistedJumpEnergy
      apply Finset.sum_congr rfl
      intro j _
      rw [aux_leftBumpOne_twistedAverageAtScale_neg phi f,
        aux_leftBumpOne_twistedAverageAtScale_neg phi f]
      have hfun :
          (fun x ↦ (-twistedAverageAtScale (t.1 j.succ) phi (fun i y ↦ f i y)) x -
              (-twistedAverageAtScale (t.1 j.castSucc) phi (fun i y ↦ f i y)) x) =
            fun x ↦ -(twistedAverageAtScale (t.1 j.succ) phi (fun i y ↦ f i y) x -
              twistedAverageAtScale (t.1 j.castSucc) phi (fun i y ↦ f i y) x) := by
            funext x
            simp only [Pi.neg_apply]
            ring
      rw [hfun]
      calc
        eLpNorm
            (fun x ↦ -(twistedAverageAtScale (t.1 j.succ) phi (fun i y ↦ f i y) x -
              twistedAverageAtScale (t.1 j.castSucc) phi (fun i y ↦ f i y) x)) 2 volume ^ 2 =
            eLpNorm
              (-(fun x ↦ twistedAverageAtScale (t.1 j.succ) phi
                  (fun i y ↦ f i y) x -
                twistedAverageAtScale (t.1 j.castSucc) phi
                  (fun i y ↦ f i y) x)) 2 volume ^ 2 := by
              rfl
        _ = eLpNorm
              (fun x ↦ twistedAverageAtScale (t.1 j.succ) phi (fun i y ↦ f i y) x -
                twistedAverageAtScale (t.1 j.castSucc) phi (fun i y ↦ f i y) x) 2 volume ^ 2 := by
              rw [eLpNorm_neg]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) :=
      hA J hJ t
end Auto
