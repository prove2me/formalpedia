-- Prove2me | solution 1 for Auto.mainBumpOneLongOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:10:46.548341+00:00
-- url     : https://prove2.me/submissions/c663478a-75ed-4217-8e83-a4ac28a2c3f6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_48.hex_ef.Thm_Auto_mainAuxOne
public import Theorems.hex_af.hex_8e.Thm_Auto_aux_mainBumpOneLongOne_psi_hypotheses
public import Theorems.hex_46.hex_50.Thm_Auto_aux_mainBumpOneLongOne_psi_twistedAverageAtScale
public import Theorems.hex_14.hex_c8.Thm_Auto_aux_mainBumpOneLongOne_eLpNorm_sq_const_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J)
    (k : aux_dyadicChain J) :
    ∑ j : Fin J,
      eLpNorm
        (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOneLongOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  let c : ℝ := 2 * C_uniPair
  have hc : 0 < c := by
    dsimp [c]
    norm_num [C_uniPair]
  let psi : SchwartzMap ℝ ℝ := aux_mainBumpOneLongOne_psi phi0 phi1
  have hpsi : aux_mainAuxiliaryHypotheses psi := by
    dsimp [psi]
    exact aux_mainBumpOneLongOne_psi_hypotheses phi0 phi1 hpair
  have hmain := mainAuxOne hn psi hpsi f 1 (by norm_num) J hJ k
  have hmain' :
      ∑ j : Fin J,
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun x ↦ psi x) (fun i x ↦ f.1 i x)) 2 volume ^ 2 ≤
        ENNReal.ofReal (C_mainAuxOne n) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
    simpa using hmain
  have hpoint (j : Fin J) :
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
            (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi1 u)
            (fun i y ↦ f.1 i y) x) =
        fun x ↦ c * twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ psi u) (fun i y ↦ f.1 i y) x := by
    funext x
    have htw := congrFun (aux_mainBumpOneLongOne_psi_twistedAverageAtScale phi0 phi1 f
      ((2 : ℝ) ^ (k.1 j.castSucc)) (zpow_ne_zero _ (by norm_num))) x
    change twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
        (fun u ↦ psi u) (fun i y ↦ f.1 i y) x =
        c⁻¹ * (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
            (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x) at htw
    calc
      twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
        twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x =
          c * (c⁻¹ * (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
            (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
              (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x)) := by
            field_simp [hc.ne']
      _ = c * twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ psi u) (fun i y ↦ f.1 i y) x := by rw [← htw]
  have hterm (j : Fin J) :
      eLpNorm
        (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 =
      ENNReal.ofReal (c ^ 2) *
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ psi u) (fun i y ↦ f.1 i y)) 2 volume ^ 2 := by
    rw [hpoint j]
    exact aux_mainBumpOneLongOne_eLpNorm_sq_const_mul c hc.le _ volume
  calc
    ∑ j : Fin J,
        eLpNorm
          (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
                (fun u ↦ phi0 u) (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
                (fun u ↦ phi1 u) (fun i y ↦ f.1 i y) x)
          2 volume ^ 2 =
        ∑ j : Fin J, ENNReal.ofReal (c ^ 2) *
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
            (fun u ↦ psi u) (fun i y ↦ f.1 i y)) 2 volume ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm j
    _ = ENNReal.ofReal (c ^ 2) *
        ∑ j : Fin J, eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc))
          (fun u ↦ psi u) (fun i y ↦ f.1 i y)) 2 volume ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (c ^ 2) *
        (ENNReal.ofReal (C_mainAuxOne n) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) :=
      mul_le_mul_of_nonneg_left hmain' bot_le
    _ = ENNReal.ofReal (C_mainBumpOneLongOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      rw [← mul_assoc]
      rw [← ENNReal.ofReal_mul (sq_nonneg c)]
      simp [C_mainBumpOneLongOne, c]
end Auto
