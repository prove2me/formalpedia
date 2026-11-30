-- Prove2me | solution 1 for Auto.aux_shortLong_mainAuxOne_finset_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:10:45.851429+00:00
-- url     : https://prove2.me/submissions/debd9805-98d1-4a5b-b123-50fc8dd3ce1d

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
public import Theorems.hex_54.hex_e1.Thm_Auto_aux_shortLong_finset_sum_as_dyadic_chain

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryHypotheses psi)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J)
    (kappa : Finset ℤ) (hcard : kappa.card ≤ J + 1)
    (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
    (∑ k ∈ kappa,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
        (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ)) ≤
      2 * ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  by_cases hkappa : kappa.Nonempty
  · obtain ⟨K, hK, hKcard, q, hsum⟩ :=
      aux_shortLong_finset_sum_as_dyadic_chain kappa hkappa
    let F : ℤ → ℝ≥0∞ := fun k ↦
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
        (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ)
    have hmain : (∑ j : Fin K, F (q.1 j.castSucc)) ≤
        ENNReal.ofReal (C_mainAuxOne n) *
          ENNReal.ofReal ((K : ℝ) ^ variationExponent n) := by
      simpa [F] using mainAuxOne hn psi hpsi f t ht K hK q
    have hexpNonneg : 0 ≤ variationExponent n := by
      unfold variationExponent
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow : (2 : ℝ) ^ (-(n : ℝ) + 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      linarith
    have hexpLeOne : variationExponent n ≤ 1 := by
      unfold variationExponent
      have hpow : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) + 2) :=
        Real.rpow_nonneg (by norm_num) _
      linarith
    have hKle : K ≤ J + 1 := by simpa [hKcard] using hcard
    have hKreal : (K : ℝ) ≤ 2 * J := by
      have hKJ : (K : ℝ) ≤ J + 1 := by exact_mod_cast hKle
      have hJreal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      nlinarith
    have htwo : (2 : ℝ) ^ variationExponent n ≤ 2 := by
      calc
        (2 : ℝ) ^ variationExponent n ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpLeOne
        _ = 2 := by norm_num
    have hpow : (K : ℝ) ^ variationExponent n ≤
        2 * (J : ℝ) ^ variationExponent n := by
      calc
        (K : ℝ) ^ variationExponent n ≤ (2 * J : ℝ) ^ variationExponent n :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hKreal hexpNonneg
        _ = (2 : ℝ) ^ variationExponent n * (J : ℝ) ^ variationExponent n :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (J : ℝ) ^ variationExponent n := by gcongr
    have hpowENN : ENNReal.ofReal ((K : ℝ) ^ variationExponent n) ≤
        2 * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      calc
        ENNReal.ofReal ((K : ℝ) ^ variationExponent n) ≤
            ENNReal.ofReal (2 * (J : ℝ) ^ variationExponent n) :=
          ENNReal.ofReal_le_ofReal hpow
        _ = 2 * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    calc
      (∑ k ∈ kappa,
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
          (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ)) =
          ∑ j : Fin K, F (q.1 j.castSucc) := hsum F
      _ ≤ ENNReal.ofReal (C_mainAuxOne n) *
          ENNReal.ofReal ((K : ℝ) ^ variationExponent n) := hmain
      _ ≤ ENNReal.ofReal (C_mainAuxOne n) *
          (2 * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) := by
        gcongr
      _ = 2 * ENNReal.ofReal (C_mainAuxOne n) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by ring
  · have hempty : kappa = ∅ := Finset.not_nonempty_iff_eq_empty.mp hkappa
    simp [hempty]
end Auto
