-- Prove2me | solution 1 for Auto.aux_reduction_per_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:52:06.566299+00:00
-- url     : https://prove2.me/submissions/1a38eabb-1c74-4d69-93f4-9dbfe3610d68

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_cd.hex_ef.Thm_Auto_aux_reduction_CincreaseDataGaussianExpansion_nonneg
public import Theorems.hex_77.hex_34.Thm_Auto_aux_reductionGamma_delta_rpow_le
public import Theorems.hex_0f.hex_28.Thm_Auto_aux_reductionGamma_k
public import Theorems.hex_18.hex_fb.Thm_Auto_aux_reductionGaussianTerm_tensor_eq_sum
public import Theorems.hex_9d.hex_b0.Thm_Auto_aux_C_inductPositiveTermsTheorem_pos
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
public import Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg
public import Theorems.hex_d2.hex_56.Thm_Auto_aux_sMultiplierTensorSquare_memDoubleSequence
public import Theorems.hex_99.hex_ce.Thm_Auto_inductPositiveTermsTheorem
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h) (N : ℕ) :
    kernelSequenceSeminorm n 2 (by omega) hn
      (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
        (aux_reductionGaussianTerm D h w N j) (reductionSigma D h j)) ≤
      ENNReal.ofReal
        (C_inductPositiveTermsTheorem * C_increaseDataGaussianExpansion *
          C_increaseDataBracketDominationCard * 16 *
          Real.rpow 2 (-((h : ℝ) / 3)) *
          (gaussianExpansionWeight (aux_reductionFinTwoNatEnum N) *
            Real.rpow ((h : ℝ) + 1 + ((aux_reductionFinTwoNatEnum N) 0 : ℝ) +
              ((aux_reductionFinTwoNatEnum N) 1 : ℝ))
              (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)))) := by
  classical
  let m := aux_reductionFinTwoNatEnum N
  let q : ℝ := 2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)
  let c : ℝ := C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3)) *
    gaussianExpansionWeight m
  let S : {b // b ∈ w.bracket.B} → KernelSequence 2 := fun b =>
    sandwichKernel (aux_reductionGamma hn D h w b.1 b.2 m)
      (aux_sMultiplierTensorSquare (aux_reductionGamma hn D h w b.1 b.2 m)) (Fin.last 1)
  have hCexpand : 0 ≤ C_increaseDataGaussianExpansion :=
    aux_reduction_CincreaseDataGaussianExpansion_nonneg
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg hCexpand (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _)
  have hS (b : {b // b ∈ w.bracket.B}) : MemKernelSequence 2 (S b) := by
    dsimp [S]
    exact sandwichKernel_memKernelSequence _ _
      (aux_sMultiplierTensorSquare_memDoubleSequence _) _
  have hrewrite :
      (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
        (aux_reductionGaussianTerm D h w N j) (reductionSigma D h j)) =
      fun j y => ∑ b ∈ w.bracket.B.attach, c * S b j y := by
    funext j y
    simpa [S, c, m] using congrFun (aux_reductionGaussianTerm_tensor_eq_sum hn D h w N j) y
  have hq0 : 0 ≤ q := by
    have hindex : (2 : ℤ) - (n : ℤ) + 1 ≤ 1 := by omega
    have hpow : (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) ≤ 2 := by
      calc
        (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) ≤ (2 : ℝ) ^ (1 : ℤ) :=
          zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hindex
        _ = 2 := by norm_num
    dsimp [q]
    linarith
  have hC : 0 ≤ C_inductPositiveTermsTheorem :=
    aux_C_inductPositiveTermsTheorem_pos.le
  have hmain (b : {b // b ∈ w.bracket.B}) :
      kernelSequenceSeminorm n 2 (by omega) hn (S b) ≤
        ENNReal.ofReal (C_inductPositiveTermsTheorem *
          Real.rpow (geometricDelta (aux_reductionGamma hn D h w b.1 b.2 m) : ℝ) q) := by
    dsimp [S]
    have hipt := inductPositiveTermsTheorem n hn
    simpa [q, aux_reductionGamma_k hn D h w b.1 b.2 m] using
      hipt (aux_reductionGamma hn D h w b.1 b.2 m)
        (aux_reductionGamma_k hn D h w b.1 b.2 m) (Fin.last 1)
  have hdelta (b : {b // b ∈ w.bracket.B}) :
      C_inductPositiveTermsTheorem *
        Real.rpow (geometricDelta (aux_reductionGamma hn D h w b.1 b.2 m) : ℝ) q ≤
      C_inductPositiveTermsTheorem *
        (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) :=
    mul_le_mul_of_nonneg_left
      (by simpa [q] using aux_reductionGamma_delta_rpow_le hn D h w b.1 b.2 m) hC
  rw [hrewrite]
  calc
    kernelSequenceSeminorm n 2 (by omega) hn
        (fun j y => ∑ b ∈ w.bracket.B.attach, c * S b j y) ≤
        ∑ b ∈ w.bracket.B.attach,
          kernelSequenceSeminorm n 2 (by omega) hn (fun j y => c * S b j y) := by
      exact aux_kernelSequenceSeminorm_finset_sum_le (n := n) (k := 2) (by omega) hn
        w.bracket.B.attach (fun b => fun j y => c * S b j y)
        (fun b _ j => aux_memW0_const_mul_nonneg (hS b j) c hc)
    _ = ∑ b ∈ w.bracket.B.attach, ENNReal.ofReal c *
        kernelSequenceSeminorm n 2 (by omega) hn (S b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [aux_kernelSequenceSeminorm_const_mul (n := n) (k := 2) (by omega) hn c hc]
    _ ≤ ∑ b ∈ w.bracket.B.attach, ENNReal.ofReal c *
        ENNReal.ofReal (C_inductPositiveTermsTheorem *
          Real.rpow (geometricDelta (aux_reductionGamma hn D h w b.1 b.2 m) : ℝ) q) := by
      apply Finset.sum_le_sum
      intro b _
      gcongr
      exact hmain b
    _ ≤ ∑ b ∈ w.bracket.B.attach, ENNReal.ofReal c *
        ENNReal.ofReal (C_inductPositiveTermsTheorem *
          (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q)) := by
      apply Finset.sum_le_sum
      intro b _
      gcongr
      exact aux_reductionGamma_delta_rpow_le hn D h w b.1 b.2 m
    _ = ENNReal.ofReal (∑ b ∈ w.bracket.B.attach, c *
        (C_inductPositiveTermsTheorem *
          (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro b _
        rw [ENNReal.ofReal_mul hc]
      · intro b _
        exact mul_nonneg hc (mul_nonneg hC
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)))
    _ ≤ ENNReal.ofReal
        (c * (C_inductPositiveTermsTheorem *
          (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) *
          C_increaseDataBracketDominationCard)) := by
      apply ENNReal.ofReal_le_ofReal
      have hnonneg : 0 ≤ c * (C_inductPositiveTermsTheorem *
          (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q)) := by
        exact mul_nonneg hc (mul_nonneg hC
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)))
      have hcard : (w.bracket.B.attach.card : ℝ) ≤ C_increaseDataBracketDominationCard := by
        have hcard' : (w.bracket.B.card : ℝ) ≤ C_increaseDataBracketDominationCard := by
          exact_mod_cast w.bracket.card_le
        simpa using hcard'
      calc
        (∑ b ∈ w.bracket.B.attach, c *
          (C_inductPositiveTermsTheorem *
            (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q))) =
            (w.bracket.B.attach.card : ℝ) *
              (c * (C_inductPositiveTermsTheorem *
                (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C_increaseDataBracketDominationCard *
              (c * (C_inductPositiveTermsTheorem *
                (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q))) :=
              mul_le_mul_of_nonneg_right hcard hnonneg
        _ = c * (C_inductPositiveTermsTheorem *
          (16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) *
          C_increaseDataBracketDominationCard) := by ring
    _ = _ := by
      dsimp [c, m, q]
      ring_nf
end Auto
