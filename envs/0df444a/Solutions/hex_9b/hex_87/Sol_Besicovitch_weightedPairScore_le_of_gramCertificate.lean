-- Prove2me | solution 1 for Besicovitch.weightedPairScore_le_of_gramCertificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:10.097481+00:00
-- url     : https://prove2.me/submissions/807fb640-6098-4a33-82d7-378162077975

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Theorems.hex_13.hex_0b.Thm_Besicovitch_gramFirstPenalty_pos
public import Theorems.hex_8a.hex_5a.Thm_Besicovitch_gramSecondPenalty_pos
public import Theorems.hex_ff.hex_98.Thm_Besicovitch_one_lt_barC_and_barC_lt_two

section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
private theorem pairCorrection_posSemidef (r : ℝ) (i j : Five) :
    (pairCorrection r i j).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star (pairVector r i j)).smul (abs_nonneg r)
private theorem certificateMatrix_posSemidef (certificate : GramCertificate) :
    (certificateMatrix certificate).PosSemidef := by
  have hfactor : (factorGram certificate).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    exact Matrix.posSemidef_vecMulVec_self_star (factorRow certificate i)
  have h := hfactor.add (pairCorrection_posSemidef (residual certificate 0 1) 0 1)
  have h := h.add (pairCorrection_posSemidef (residual certificate 0 2) 0 2)
  have h := h.add (pairCorrection_posSemidef (residual certificate 0 3) 0 3)
  have h := h.add (pairCorrection_posSemidef (residual certificate 0 4) 0 4)
  have h := h.add (pairCorrection_posSemidef (residual certificate 1 2) 1 2)
  have h := h.add (pairCorrection_posSemidef (residual certificate 1 3) 1 3)
  have h := h.add (pairCorrection_posSemidef (residual certificate 1 4) 1 4)
  have h := h.add (pairCorrection_posSemidef (residual certificate 2 3) 2 3)
  have h := h.add (pairCorrection_posSemidef (residual certificate 2 4) 2 4)
  exact h.add (pairCorrection_posSemidef (residual certificate 3 4) 3 4)
private theorem abs_mul_pairSign (r : ℝ) : |r| * pairSign r = r := by
  by_cases hr : 0 ≤ r
  · simp [pairSign, hr, abs_of_nonneg hr]
  · simp [pairSign, hr, abs_of_neg (lt_of_not_ge hr)]
@[simp]
private theorem pairCorrection_apply_pair (r : ℝ) {i j : Five} (hij : i ≠ j) :
    pairCorrection r i j i j = r := by
  simp [pairCorrection, Matrix.vecMulVec, pairVector, hij.symm, abs_mul_pairSign]
@[simp]
private theorem pairCorrection_apply_pair_rev (r : ℝ) {i j : Five} (hij : i ≠ j) :
    pairCorrection r i j j i = r := by
  simp [pairCorrection, Matrix.vecMulVec, pairVector, hij.symm, abs_mul_pairSign, mul_comm]
@[simp]
private theorem pairCorrection_apply_left_left (r : ℝ) {i j : Five} :
    pairCorrection r i j i i = |r| := by
  simp [pairCorrection, Matrix.vecMulVec, pairVector]
@[simp]
private theorem pairCorrection_apply_right_right (r : ℝ) {i j : Five} (hij : i ≠ j) :
    pairCorrection r i j j j = |r| := by
  by_cases hr : 0 ≤ r <;>
    simp [pairCorrection, Matrix.vecMulVec, pairVector, pairSign, hij.symm, hr]
@[simp]
private theorem pairCorrection_apply_zero_left (r : ℝ) {i j k l : Five}
    (hki : k ≠ i) (hkj : k ≠ j) : pairCorrection r i j k l = 0 := by
  simp [pairCorrection, Matrix.vecMulVec, pairVector, hki, hkj]
@[simp]
private theorem pairCorrection_apply_zero_right (r : ℝ) {i j k l : Five}
    (hli : l ≠ i) (hlj : l ≠ j) : pairCorrection r i j k l = 0 := by
  simp [pairCorrection, Matrix.vecMulVec, pairVector, hli, hlj]
private theorem factorGram_apply_comm (certificate : GramCertificate) (i j : Five) :
    factorGram certificate i j = factorGram certificate j i := by
  simp only [factorGram, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
@[simp] private theorem factorGram_10 (certificate : GramCertificate) :
    factorGram certificate 1 0 = factorGram certificate 0 1 :=
  factorGram_apply_comm certificate 1 0
@[simp] private theorem factorGram_20 (certificate : GramCertificate) :
    factorGram certificate 2 0 = factorGram certificate 0 2 :=
  factorGram_apply_comm certificate 2 0
@[simp] private theorem factorGram_21 (certificate : GramCertificate) :
    factorGram certificate 2 1 = factorGram certificate 1 2 :=
  factorGram_apply_comm certificate 2 1
@[simp] private theorem factorGram_30 (certificate : GramCertificate) :
    factorGram certificate 3 0 = factorGram certificate 0 3 :=
  factorGram_apply_comm certificate 3 0
@[simp] private theorem factorGram_31 (certificate : GramCertificate) :
    factorGram certificate 3 1 = factorGram certificate 1 3 :=
  factorGram_apply_comm certificate 3 1
@[simp] private theorem factorGram_32 (certificate : GramCertificate) :
    factorGram certificate 3 2 = factorGram certificate 2 3 :=
  factorGram_apply_comm certificate 3 2
@[simp] private theorem factorGram_40 (certificate : GramCertificate) :
    factorGram certificate 4 0 = factorGram certificate 0 4 :=
  factorGram_apply_comm certificate 4 0
@[simp] private theorem factorGram_41 (certificate : GramCertificate) :
    factorGram certificate 4 1 = factorGram certificate 1 4 :=
  factorGram_apply_comm certificate 4 1
@[simp] private theorem factorGram_42 (certificate : GramCertificate) :
    factorGram certificate 4 2 = factorGram certificate 2 4 :=
  factorGram_apply_comm certificate 4 2
@[simp] private theorem factorGram_43 (certificate : GramCertificate) :
    factorGram certificate 4 3 = factorGram certificate 3 4 :=
  factorGram_apply_comm certificate 4 3
private theorem certificateMatrix_offDiagonal (certificate : GramCertificate) {i j : Five}
    (hij : i ≠ j) :
    certificateMatrix certificate i j = targetOffDiagonal certificate i j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [certificateMatrix, residual, targetOffDiagonal]
private theorem certificateMatrix_diagonal₀ (certificate : GramCertificate) :
    certificateMatrix certificate 0 0 = diagonal₀ certificate := by
  simp [certificateMatrix, diagonal₀]
private theorem certificateMatrix_diagonal₁ (certificate : GramCertificate) :
    certificateMatrix certificate 1 1 = diagonal₁ certificate := by
  simp [certificateMatrix, diagonal₁]
private theorem certificateMatrix_diagonal₂ (certificate : GramCertificate) :
    certificateMatrix certificate 2 2 = diagonal₂ certificate := by
  simp [certificateMatrix, diagonal₂]
private theorem certificateMatrix_diagonal₃ (certificate : GramCertificate) :
    certificateMatrix certificate 3 3 = diagonal₃ certificate := by
  simp [certificateMatrix, diagonal₃]
private theorem certificateMatrix_diagonal₄ (certificate : GramCertificate) :
    certificateMatrix certificate 4 4 = diagonal₄ certificate := by
  simp [certificateMatrix, diagonal₄]
private theorem gram_sum_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (certificate : GramCertificate) (v : Five → E) :
    0 ≤ ∑ i, ∑ j, certificateMatrix certificate i j * ⟪v i, v j⟫_ℝ := by
  have hmatrix := (certificateMatrix_posSemidef certificate).hadamard
    (Matrix.posSemidef_gram ℝ v)
  have h := hmatrix.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using h
private theorem certificate_gram_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (certificate : GramCertificate) (e p₁ p₂ w₁ w₂ : E) :
    0 ≤ diagonal₀ certificate * ‖e‖ ^ 2 +
      diagonal₁ certificate * ‖p₁‖ ^ 2 +
      diagonal₂ certificate * ‖p₂‖ ^ 2 +
      diagonal₃ certificate * ‖w₁‖ ^ 2 +
      diagonal₄ certificate * ‖w₂‖ ^ 2 +
      2 * (certificate.alpha₀ + certificate.alpha₂ + certificate.alpha₄) * ⟪e, p₁⟫_ℝ +
      2 * (certificate.alpha₁ + certificate.alpha₅) * ⟪e, p₂⟫_ℝ +
      2 * (certificate.alpha₀ + certificate.alpha₃ + certificate.alpha₅) * ⟪e, w₁⟫_ℝ +
      2 * (certificate.alpha₁ + certificate.alpha₄) * ⟪e, w₂⟫_ℝ +
      2 * certificate.etaP * ⟪p₁, p₂⟫_ℝ -
      2 * certificate.alpha₀ * ⟪p₁, w₁⟫_ℝ -
      2 * certificate.alpha₄ * ⟪p₁, w₂⟫_ℝ -
      2 * certificate.alpha₅ * ⟪p₂, w₁⟫_ℝ -
      2 * certificate.alpha₁ * ⟪p₂, w₂⟫_ℝ +
      2 * certificate.etaW * ⟪w₁, w₂⟫_ℝ := by
  let v : Five → E := ![e, p₁, p₂, w₁, w₂]
  have h := gram_sum_nonneg certificate v
  simp [Fin.sum_univ_five, v] at h
  rw [certificateMatrix_diagonal₀, certificateMatrix_diagonal₁,
    certificateMatrix_diagonal₂, certificateMatrix_diagonal₃,
    certificateMatrix_diagonal₄] at h
  rw [certificateMatrix_offDiagonal certificate (by decide : (0 : Five) ≠ 1),
    certificateMatrix_offDiagonal certificate (by decide : (0 : Five) ≠ 2),
    certificateMatrix_offDiagonal certificate (by decide : (0 : Five) ≠ 3),
    certificateMatrix_offDiagonal certificate (by decide : (0 : Five) ≠ 4),
    certificateMatrix_offDiagonal certificate (by decide : (1 : Five) ≠ 0),
    certificateMatrix_offDiagonal certificate (by decide : (1 : Five) ≠ 2),
    certificateMatrix_offDiagonal certificate (by decide : (1 : Five) ≠ 3),
    certificateMatrix_offDiagonal certificate (by decide : (1 : Five) ≠ 4),
    certificateMatrix_offDiagonal certificate (by decide : (2 : Five) ≠ 0),
    certificateMatrix_offDiagonal certificate (by decide : (2 : Five) ≠ 1),
    certificateMatrix_offDiagonal certificate (by decide : (2 : Five) ≠ 3),
    certificateMatrix_offDiagonal certificate (by decide : (2 : Five) ≠ 4),
    certificateMatrix_offDiagonal certificate (by decide : (3 : Five) ≠ 0),
    certificateMatrix_offDiagonal certificate (by decide : (3 : Five) ≠ 1),
    certificateMatrix_offDiagonal certificate (by decide : (3 : Five) ≠ 2),
    certificateMatrix_offDiagonal certificate (by decide : (3 : Five) ≠ 4),
    certificateMatrix_offDiagonal certificate (by decide : (4 : Five) ≠ 0),
    certificateMatrix_offDiagonal certificate (by decide : (4 : Five) ≠ 1),
    certificateMatrix_offDiagonal certificate (by decide : (4 : Five) ≠ 2),
    certificateMatrix_offDiagonal certificate (by decide : (4 : Five) ≠ 3)] at h
  simp [targetOffDiagonal, real_inner_comm] at h
  nlinarith
private theorem positivePart_sub_negativePart (x : ℝ) :
    positivePart x - negativePart x = x := by
  by_cases hx : 0 ≤ x
  · simp [positivePart, negativePart, hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [positivePart, negativePart, hx', neg_nonneg.mpr hx']
private theorem positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x := le_max_right _ _
private theorem negativePart_nonneg (x : ℝ) : 0 ≤ negativePart x := le_max_right _ _
private theorem weighted_norm_tangent {E : Type*} [SeminormedAddCommGroup E]
    (x : E) (weight alpha : ℝ) (halpha : 0 < alpha) :
    weight * ‖x‖ ≤ alpha * ‖x‖ ^ 2 + weight ^ 2 / (4 * alpha) := by
  have hdiv : (4 * alpha) * (weight ^ 2 / (4 * alpha)) = weight ^ 2 := by
    field_simp [halpha.ne']
  nlinarith [sq_nonneg (2 * alpha * ‖x‖ - weight)]
private theorem radial_secant {r d l u : ℝ} (hd : 0 ≤ d) (hl : l ≤ r) (hu : r ≤ u)
    (hsum : 0 < l + u) :
    -d * r ≤ -d / (l + u) * r ^ 2 - d * l * u / (l + u) := by
  have hproduct : 0 ≤ (r - l) * (u - r) :=
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hbase : r ^ 2 + l * u ≤ (l + u) * r := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hbase (div_nonneg hd hsum.le)
  field_simp [hsum.ne'] at hscaled ⊢
  nlinarith
private theorem norm_sub_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e x y : E) :
    ‖e - x - y‖ ^ 2 = ‖e‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 -
      2 * ⟪e, x⟫_ℝ - 2 * ⟪e, y⟫_ℝ + 2 * ⟪x, y⟫_ℝ := by
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_left]
  ring
private theorem balance_mul_sq_le {a r l u : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hru : r ≤ u) :
    a * r ^ 2 ≤ positivePart a * u ^ 2 - negativePart a * l ^ 2 := by
  have hr := hl.trans hlr
  have hu := hr.trans hru
  have hupperSq := (sq_le_sq₀ hr hu).2 hru
  have hlowerSq := (sq_le_sq₀ hl hr).2 hlr
  have hupper := mul_le_mul_of_nonneg_left hupperSq (positivePart_nonneg a)
  have hlower := mul_le_mul_of_nonneg_left hlowerSq (negativePart_nonneg a)
  have hparts := congrArg (fun x : ℝ ↦ x * r ^ 2) (positivePart_sub_negativePart a)
  linarith only [hparts, hupper, hlower]
private theorem certificate_dual_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (certificate : GramCertificate) (hvalid : certificate.Valid)
    (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1) (hp₁ : ‖p₁‖ ≤ 1)
    (hw₁ : ‖w₁‖ ≤ 1) (hp₁Lower : redFirstLower certificate ≤ ‖p₁‖)
    (hw₁Lower : blueFirstLower certificate ≤ ‖w₁‖)
    (hpsep : barC ≤ ‖p₁ - p₂‖) (hwsep : barC ≤ ‖w₁ - w₂‖)
    (hpLower : (certificate.pLower : ℝ) ≤ ‖p₂‖)
    (hpUpper : ‖p₂‖ ≤ certificate.pUpper)
    (hwLower : (certificate.wLower : ℝ) ≤ ‖w₂‖)
    (hwUpper : ‖w₂‖ ≤ certificate.wUpper) :
    (certificate.alpha₀ + certificate.alpha₁ + certificate.alpha₂ + certificate.alpha₃ +
        certificate.alpha₄ + certificate.alpha₅) * ‖e‖ ^ 2 +
      (certificate.alpha₀ + certificate.alpha₂ + certificate.alpha₄ -
        gramFirstPenalty / (redFirstLower certificate + 1)) * ‖p₁‖ ^ 2 +
      (certificate.alpha₁ + certificate.alpha₅ -
        gramSecondPenalty / (certificate.pLower + certificate.pUpper)) * ‖p₂‖ ^ 2 +
      (certificate.alpha₀ + certificate.alpha₃ + certificate.alpha₅ -
        gramFirstPenalty / (blueFirstLower certificate + 1)) * ‖w₁‖ ^ 2 +
      (certificate.alpha₁ + certificate.alpha₄ -
        gramSecondPenalty / (certificate.wLower + certificate.wUpper)) * ‖w₂‖ ^ 2 -
      2 * (certificate.alpha₀ + certificate.alpha₂ + certificate.alpha₄) * ⟪e, p₁⟫_ℝ -
      2 * (certificate.alpha₁ + certificate.alpha₅) * ⟪e, p₂⟫_ℝ -
      2 * (certificate.alpha₀ + certificate.alpha₃ + certificate.alpha₅) * ⟪e, w₁⟫_ℝ -
      2 * (certificate.alpha₁ + certificate.alpha₄) * ⟪e, w₂⟫_ℝ +
      2 * certificate.alpha₀ * ⟪p₁, w₁⟫_ℝ +
      2 * certificate.alpha₄ * ⟪p₁, w₂⟫_ℝ +
      2 * certificate.alpha₅ * ⟪p₂, w₁⟫_ℝ +
      2 * certificate.alpha₁ * ⟪p₂, w₂⟫_ℝ ≤ dualRadialBound certificate := by
  obtain ⟨hpL1, hpLU, hpU1, hwL1, hwLU, hwU1, _, _, _, _, _, _, hetaP, hetaW, _⟩ := hvalid
  have hbarC := one_lt_barC_and_barC_lt_two.1
  have hredLower : (0 : ℝ) ≤ redFirstLower certificate := by
    simp only [redFirstLower]; linarith
  have hblueLower : (0 : ℝ) ≤ blueFirstLower certificate := by
    simp only [blueFirstLower]; linarith
  have hpSum : (0 : ℝ) < certificate.pLower + certificate.pUpper := by linarith
  have hwSum : (0 : ℝ) < certificate.wLower + certificate.wUpper := by linarith
  have hpsepSq := (sq_le_sq₀ (by linarith) (norm_nonneg _)).2 hpsep
  have hwsepSq := (sq_le_sq₀ (by linarith) (norm_nonneg _)).2 hwsep
  rw [norm_sub_sq_real] at hpsepSq hwsepSq
  have hb₀ := balance_mul_sq_le (a := balance₁ certificate) hredLower hp₁Lower hp₁
  have hb₁ := balance_mul_sq_le (a := balance₂ certificate) (by linarith) hpLower hpUpper
  have hb₂ := balance_mul_sq_le (a := balance₃ certificate) hblueLower hw₁Lower hw₁
  have hb₃ := balance_mul_sq_le (a := balance₄ certificate) (by linarith) hwLower hwUpper
  have hgram := certificate_gram_nonneg certificate e p₁ p₂ w₁ w₂
  simp only [dualRadialBound, balance₀, balance₁, balance₂, balance₃,
    balance₄, he, one_pow] at hgram hb₀ hb₁ hb₂ hb₃ ⊢
  have hpsepWeighted := mul_le_mul_of_nonneg_left hpsepSq hetaP
  have hwsepWeighted := mul_le_mul_of_nonneg_left hwsepSq hetaW
  linarith only [hgram, hb₀, hb₁, hb₂, hb₃, hpsepWeighted, hwsepWeighted]
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
namespace Besicovitch
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (certificate : GramCertificate) (hvalid : certificate.Valid)
    (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1) (hp₁ : ‖p₁‖ ≤ 1)
    (hw₁ : ‖w₁‖ ≤ 1) (hpsep : barC ≤ ‖p₁ - p₂‖)
    (hwsep : barC ≤ ‖w₁ - w₂‖)
    (hpLower : (certificate.pLower : ℝ) ≤ ‖p₂‖)
    (hpUpper : ‖p₂‖ ≤ certificate.pUpper)
    (hwLower : (certificate.wLower : ℝ) ≤ ‖w₂‖)
    (hwUpper : ‖w₂‖ ≤ certificate.wUpper) :
    weightedPairScore e barC gramLambda gramMu p₁ p₂ w₁ w₂ ≤ -(1 / 2000) := by
  obtain ⟨hpL1, hpLU, hpU1, hwL1, hwLU, hwU1, ha₀, ha₁, ha₂, ha₃, ha₄, ha₅,
    hetaP, hetaW, hbound⟩ := hvalid
  have hbarC := one_lt_barC_and_barC_lt_two.1
  have hpSum : (0 : ℝ) < certificate.pLower + certificate.pUpper := by linarith
  have hwSum : (0 : ℝ) < certificate.wLower + certificate.wUpper := by linarith
  -- the separation forces the first radii away from the origin
  have hp₁Lower : redFirstLower certificate ≤ ‖p₁‖ := by
    have := norm_sub_le p₁ p₂
    simp only [redFirstLower]; linarith
  have hw₁Lower : blueFirstLower certificate ≤ ‖w₁‖ := by
    have := norm_sub_le w₁ w₂
    simp only [blueFirstLower]; linarith
  have hredLower : (0 : ℝ) ≤ redFirstLower certificate := by
    simp only [redFirstLower]; linarith
  have hblueLower : (0 : ℝ) ≤ blueFirstLower certificate := by
    simp only [blueFirstLower]; linarith
  have hdual := certificate_dual_bound certificate
    ⟨hpL1, hpLU, hpU1, hwL1, hwLU, hwU1, ha₀, ha₁, ha₂, ha₃, ha₄, ha₅, hetaP, hetaW,
      hbound⟩ e p₁ p₂ w₁ w₂ he hp₁ hw₁ hp₁Lower hw₁Lower hpsep hwsep hpLower
      hpUpper hwLower hwUpper
  -- six quadratic norm tangents
  have ht₀ := weighted_norm_tangent (e - p₁ - w₁) (1 + gramLambda) certificate.alpha₀ ha₀
  have ht₁ := weighted_norm_tangent (e - p₂ - w₂) 1 certificate.alpha₁ ha₁
  have ht₂ := weighted_norm_tangent (e - p₁) (gramMu / 2) certificate.alpha₂ ha₂
  have ht₃ := weighted_norm_tangent (e - w₁) (gramMu / 2) certificate.alpha₃ ha₃
  have ht₄ := weighted_norm_tangent (e - p₁ - w₂) (gramMu / 2) certificate.alpha₄ ha₄
  have ht₅ := weighted_norm_tangent (e - w₁ - p₂) (gramMu / 2) certificate.alpha₅ ha₅
  rw [norm_sub_sub_sq e p₁ w₁] at ht₀
  rw [norm_sub_sub_sq e p₂ w₂] at ht₁
  rw [norm_sub_sq_real] at ht₂ ht₃
  rw [norm_sub_sub_sq e p₁ w₂] at ht₄
  rw [norm_sub_sub_sq e w₁ p₂] at ht₅
  have hcomm : ⟪w₁, p₂⟫_ℝ = ⟪p₂, w₁⟫_ℝ := real_inner_comm _ _
  -- four radial secants
  have hr₀ := radial_secant (d := gramFirstPenalty) (l := redFirstLower certificate) (u := 1)
    (r := ‖p₁‖) gramFirstPenalty_pos.le hp₁Lower hp₁ (by linarith)
  have hr₁ := radial_secant (d := gramSecondPenalty) (l := certificate.pLower)
    (u := certificate.pUpper) (r := ‖p₂‖) gramSecondPenalty_pos.le hpLower hpUpper hpSum
  have hr₂ := radial_secant (d := gramFirstPenalty) (l := blueFirstLower certificate) (u := 1)
    (r := ‖w₁‖) gramFirstPenalty_pos.le hw₁Lower hw₁ (by linarith)
  have hr₃ := radial_secant (d := gramSecondPenalty) (l := certificate.wLower)
    (u := certificate.wUpper) (r := ‖w₂‖) gramSecondPenalty_pos.le hwLower hwUpper hwSum
  simp only [he, one_pow] at ht₀ ht₁ ht₂ ht₃ ht₄ ht₅ hdual
  have hscore : weightedPairScore e barC gramLambda gramMu p₁ p₂ w₁ w₂ ≤
      certificate.upperBound := by
    have htangent := add_le_add (add_le_add (add_le_add ht₀ ht₁) (add_le_add ht₂ ht₃))
      (add_le_add ht₄ ht₅)
    have hradial := add_le_add (add_le_add hr₀ hr₁) (add_le_add hr₂ hr₃)
    rw [hcomm] at htangent
    simp only [weightedPairScore, GramCertificate.upperBound] at ⊢
    rw [show weightedFirstPenalty barC gramLambda gramMu / 2 = gramFirstPenalty from rfl,
      show weightedSecondPenalty barC gramLambda gramMu / 2 = gramSecondPenalty from rfl]
    ring_nf at htangent hradial hdual ⊢
    linarith only [htangent, hradial, hdual]
  linarith [hscore, hbound]
end Besicovitch
