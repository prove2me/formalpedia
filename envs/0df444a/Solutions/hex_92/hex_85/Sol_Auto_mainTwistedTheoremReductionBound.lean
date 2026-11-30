-- Prove2me | solution 1 for Auto.mainTwistedTheoremReductionBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:19:13.05131+00:00
-- url     : https://prove2.me/submissions/6a7ba9ab-c28b-43a8-8e73-694a9eebb2a3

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
public import Theorems.hex_6e.hex_00.Thm_Auto_aux_mainBumpOne_C_long_pos
public import Theorems.hex_bf.hex_41.Thm_Auto_aux_mainBumpTwo_phiThree_eq_rescaled
public import Theorems.hex_51.hex_e4.Thm_Auto_aux_leftBump_phiOne_eq_scaled_thetaTilde
public import Theorems.hex_7f.hex_ee.Thm_Auto_aux_leftBumpOne_long_nonneg
public import Theorems.hex_4a.hex_07.Thm_Auto_aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour
public import Theorems.hex_6f.hex_d0.Thm_Auto_constantMainTwistedTheoremReduction
public import Theorems.hex_6c.hex_f9.Thm_Auto_aux_mainTwisted_phiZero_memLp_of_phiThree_eq
public import Theorems.hex_f2.hex_e9.Thm_Auto_aux_mainTwisted_phiOne_memLp_of_thetaTilde_eq
public import Theorems.hex_3d.hex_8e.Thm_Auto_aux_mainTwisted_phiTwo_memLp_of_phiFour_eq
public import Theorems.hex_dc.hex_1d.Thm_Auto_aux_mainTwisted_terminal_aggregation
public import Theorems.hex_49.hex_66.Thm_Auto_aux_mainTwisted_mainBumpOne_energy
public import Theorems.hex_94.hex_e2.Thm_Auto_aux_mainTwisted_high_phiZero_energy
public import Theorems.hex_74.hex_43.Thm_Auto_aux_mainTwisted_high_phiOne_energy
public import Theorems.hex_93.hex_0f.Thm_Auto_aux_mainTwisted_high_phiTwo_energy
public import Theorems.hex_b4.hex_78.Thm_Auto_aux_mainTwisted_low_high_phiZero_energy
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_ea.hex_c9.Thm_Auto_existsUniversalPair


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    ∀ (J : ℕ), 0 < J → ∀ (t : Fin (J + 1) → ℝ),
      StrictMono t → (∀ j, 0 < t j) →
      ∀ f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ,
        (∀ i, eLpNorm (f i) ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2)) volume = 1) →
        ∑ j : Fin J, eLpNorm
            (fun x ↦ twistedAverageAtScale (t j.succ) unitIntervalIndicator
                (fun i y ↦ f i y) x -
              twistedAverageAtScale (t j.castSucc) unitIntervalIndicator
                (fun i y ↦ f i y) x)
            2 volume ^ 2 ≤
          ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal
            ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) := by
  classical
  intro J hJ t ht htpos f hf
  obtain ⟨phi0, phi1, hpair⟩ := existsUniversalPair
  let b : windowBasedBumpFunctions := ⟨phi0, phi1, hpair⟩
  let F : ReductionNormalizedTuple n := ⟨f, hf⟩
  let T : aux_scaleChain J := ⟨t, ht, htpos⟩
  let R : ℝ≥0∞ := ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  have hI : MemLp (aux_indicator (Set.Icc (0 : ℝ) 1)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc (1 : ℝ)
      (Or.inr measure_Icc_lt_top.ne)
  have hphi0 : MemLp (fun x ↦ b.phi0 x) 2 volume := b.phi0.memLp 2 volume
  have hzero (k : ℤ) : MemLp (windowBasedBumpFunctions.phiZero b k) 2 volume :=
    aux_mainTwisted_phiZero_memLp_of_phiThree_eq b k
      (aux_mainBumpTwo_phiThree_eq_rescaled b k)
  have hone (k : ℤ) : MemLp (windowBasedBumpFunctions.phiOne b k) 2 volume :=
    aux_mainTwisted_phiOne_memLp_of_thetaTilde_eq b k
      (aux_leftBump_phiOne_eq_scaled_thetaTilde b k)
  have htwo (k : ℤ) : MemLp (windowBasedBumpFunctions.phiTwo b k) 2 volume :=
    aux_mainTwisted_phiTwo_memLp_of_phiFour_eq b k
      (aux_leftBumpOne_phiTwo_eq_neg_oneRescaled_phiFour b k)
  have hAuxOne : 0 ≤ C_mainAuxOne n := aux_C_mainAuxOne_nonneg n
  have hAuxTwo : 0 ≤ C_mainAuxTwo n := by
    unfold C_mainAuxTwo
    exact mul_nonneg (by norm_num) hAuxOne
  have hC0 : 0 ≤ C_mainBumpOne n := by
    unfold C_mainBumpOne
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hAuxOne)
      (mul_nonneg (by norm_num) (aux_mainBumpOne_C_long_pos n).le)
  have hC1 : 0 ≤ C_mainBumpTwo n := by
    unfold C_mainBumpTwo
    exact mul_nonneg hAuxTwo (sq_nonneg _)
  have hC2 : 0 ≤ C_leftBump n := by
    unfold C_leftBump
    exact mul_nonneg hAuxTwo (sq_nonneg _)
  have hC3 : 0 ≤ C_leftBumpOne n := by
    unfold C_leftBumpOne
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (aux_leftBumpOne_long_nonneg n))
  have h0 : ∑ j : Fin J, (aux_mainTwisted_jumpNorm F.1 T j (fun x ↦ b.phi0 x)) ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOne n) * R := by
    simpa only [R] using aux_mainTwisted_mainBumpOne_energy hn b F T hJ
  have hhighZero := aux_mainTwisted_high_phiZero_energy hn b F J hJ T hC1
  have hlowZero := aux_mainTwisted_low_high_phiZero_energy hn b F J hJ T hC1 hhighZero
  have h1 : ∑ j : Fin J,
      (aux_mainTwisted_jumpNorm F.1 T j (windowBasedBumpFunctions.phiZero b (-2)) +
        (aux_mainTwisted_jumpNorm F.1 T j (windowBasedBumpFunctions.phiZero b (-1)) +
          aux_mainTwisted_jumpNorm F.1 T j (windowBasedBumpFunctions.phiZero b 0)) +
        ∑' q : ℕ, aux_mainTwisted_jumpNorm F.1 T j
          (windowBasedBumpFunctions.phiZero b ((q + 1 : ℕ) : ℤ))) ^ 2 ≤
      ENNReal.ofReal (64 * C_mainBumpTwo n) * R := by
    simpa only [aux_mainTwisted_jumpNorm, aux_mainTwisted_low_jumpNorm, R, add_assoc] using hlowZero
  have hhighOne := aux_mainTwisted_high_phiOne_energy hn b F J hJ T hC2
  have h2 : ∑ j : Fin J,
      (∑' q : ℕ, aux_mainTwisted_jumpNorm F.1 T j
        (windowBasedBumpFunctions.phiOne b (-((q + 1 : ℕ) : ℤ)))) ^ 2 ≤
      ENNReal.ofReal (C_leftBump n) * R := by
    simpa only [aux_mainTwisted_jumpNorm, R] using hhighOne
  have hhighTwo := aux_mainTwisted_high_phiTwo_energy hn b F J hJ T hC3
  have h3 : ∑ j : Fin J,
      (∑' q : ℕ, aux_mainTwisted_jumpNorm F.1 T j
        (windowBasedBumpFunctions.phiTwo b (-((q + 1 : ℕ) : ℤ)))) ^ 2 ≤
      ENNReal.ofReal (64 * C_leftBumpOne n) * R := by
    simpa only [aux_mainTwisted_jumpNorm, R] using hhighTwo
  have hmain := aux_mainTwisted_terminal_aggregation hn b F.1 T R hI hphi0 hzero hone htwo
    hC0 hC1 hC2 hC3 h0 h1 h2 h3
  have hconst : C_mainTwistedTheorem n < (2 : ℝ) ^ 666 :=
    constantMainTwistedTheoremReduction hn
  calc
    ∑ j : Fin J, eLpNorm
        (fun x ↦ twistedAverageAtScale (t j.succ) unitIntervalIndicator
            (fun i y ↦ f i y) x -
          twistedAverageAtScale (t j.castSucc) unitIntervalIndicator
            (fun i y ↦ f i y) x)
        2 volume ^ 2 =
        ∑ j : Fin J,
          (aux_mainTwisted_jumpNorm F.1 T j (aux_indicator (Set.Icc (0 : ℝ) 1))) ^ 2 := by
            rfl
    _ ≤ ENNReal.ofReal (C_mainTwistedTheorem n) * R := hmain
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 666) * R := by
      simpa [mul_comm] using
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hconst.le) R
    _ = ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal
        ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) := by
          rfl
end Auto
