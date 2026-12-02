-- Prove2me | solution 1 for UnitaryProducts.Paper.sharpFamily_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:45.09402+00:00
-- url     : https://prove2.me/submissions/738b0b34-7db6-4d2c-bd0d-89c648953a54

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Theorems.hex_24.hex_0a.Thm_UnitaryProducts_Prose_localSteps_isHermitian_sharpZ
public import Theorems.hex_b4.hex_42.Thm_UnitaryProducts_Prose_localSteps_isHermitian_sharpFamily
public import Theorems.hex_4a.hex_9a.Thm_UnitaryProducts_Prose_localSteps_hasDerivAt_sharpEvolution
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
namespace UnitaryProducts.Paper
end UnitaryProducts.Paper
namespace UnitaryProducts.Prose
open UnitaryProducts.Paper
end UnitaryProducts.Prose
namespace UnitaryProducts.Paper
open UnitaryProducts.Prose
private theorem norm_sharpZ : ‖Matrix.diagonal ![(1 : ℂ), -1]‖ = 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_) ?_
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![(1 : ℂ), -1] : Fin 2 → ℂ) 0
private theorem norm_sharpFamily (s : ℝ) : ‖sharpFamily s‖ = s ^ 2 := by
  rw [sharpFamily, norm_smul, norm_sharpZ, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
private theorem hasDerivAt_sharpFamily (s : ℝ) :
    HasDerivAt sharpFamily ((2 * s) • Matrix.diagonal ![(1 : ℂ), -1]) s := by
  unfold sharpFamily
  refine ((hasDerivAt_pow 2 s).smul_const (Matrix.diagonal ![(1 : ℂ), -1])).congr_deriv ?_
  simp
private theorem derivWithin_sharpFamily {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin sharpFamily (Icc (0 : ℝ) 1) s = (2 * s) • Matrix.diagonal ![(1 : ℂ), -1] :=
  (hasDerivAt_sharpFamily s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Prose
namespace UnitaryProducts.Paper
theorem _root_.solution {T : ℝ} (hT : 0 < T) {N : ℕ} :
    (∀ s ∈ Icc (0 : ℝ) 1, (sharpFamily s).IsHermitian) ∧
    ContDiffOn ℝ 1 sharpFamily (Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖derivWithin sharpFamily (Icc (0 : ℝ) 1) t - derivWithin sharpFamily (Icc (0 : ℝ) 1) s‖ ≤
        2 * |t - s|) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ‖derivWithin sharpFamily (Icc (0 : ℝ) 1) s‖ ≤ 2) ∧
    (∀ j : ℕ, j ≤ N → ∀ hj : (sharpFamily (j / N)).IsHermitian, ∀ p q,
      (T / N) * |hj.eigenvalues p - hj.eigenvalues q| ≤ 2 * T / N) ∧
    ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T := by
  refine ⟨fun s _ ↦ localSteps_isHermitian_sharpFamily s, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.pow 2).smul contDiff_const).contDiffOn
  · intro s hs t ht
    rw [derivWithin_sharpFamily ht, derivWithin_sharpFamily hs, ← sub_smul, norm_smul,
      norm_sharpZ, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_two]
  · intro s hs
    rw [derivWithin_sharpFamily hs, norm_smul, norm_sharpZ, mul_one, Real.norm_eq_abs, abs_mul,
      abs_two, abs_of_nonneg hs.1]
    linarith [hs.2]
  · intro j hjN hj p q
    have hsq : ((j : ℝ) / N) ^ 2 ≤ 1 :=
      pow_le_one₀ (walkCubic_sample hjN).1 (walkCubic_sample hjN).2
    have heig : ∀ i, |hj.eigenvalues i| ≤ 1 := by
      intro i
      have hm := spectrum.norm_le_norm_of_mem (hj.eigenvalues_mem_spectrum_real i)
      rw [Real.norm_eq_abs] at hm
      exact (hm.trans_eq (norm_sharpFamily _)).trans hsq
    have hdiff : |hj.eigenvalues p - hj.eigenvalues q| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [heig p, heig q])
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
  · refine ⟨fun t ↦ UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (t ^ 3 / (3 * T ^ 2)),
      ?_, ?_, ?_, ∅, countable_empty, ?_⟩
    · exact fun t _ ↦
        (localSteps_hasDerivAt_sharpEvolution hT.ne' t).continuousAt.continuousWithinAt
    · simp [UnitaryProducts.evol_zero]
    · exact fun t _ ↦ UnitaryProducts.star_evol_mul_self localSteps_isHermitian_sharpZ _
    · exact fun t _ _ ↦ (localSteps_hasDerivAt_sharpEvolution hT.ne' t).hasDerivWithinAt
end UnitaryProducts.Paper
