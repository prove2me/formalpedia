-- Prove2me | solution 1 for Auto.aux_fourierProfile_decay_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:40.999658+00:00
-- url     : https://prove2.me/submissions/5b76512f-9165-422b-8d29-845ff8159474

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_a1.Thm_Auto_aux_smoothDecay2_pointwise

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) (g : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hg : ContDiff ℝ N g)
    (hsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 1)
    (hprofile : ∀ k : ℕ, k ≤ N → ∀ xi : ℝ,
      ‖iteratedDeriv k g xi‖ ≤ B) (x : ℝ) :
    ‖FourierTransformInv.fourierInv g x‖ ≤
      (2 : ℝ) ^ (N + 2) * B * bracketBump x ^ N := by
  let q : ℝ := (2 * Real.pi)⁻¹
  let V : ℝ := (volume (tsupport g)).toReal
  let M : ℝ := max (sSup (Set.range fun xi : ℝ => ‖g xi‖))
    (q ^ N * sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖))
  have hcompact : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqpos : 0 < q := by
    dsimp [q]
    positivity
  have hqle : q ≤ 1 := by
    dsimp [q]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by nlinarith [Real.pi_gt_three] : 0 < 2 * Real.pi)).2
    nlinarith [Real.pi_gt_three]
  have hqpow : q ^ N ≤ 1 := by
    simpa using pow_le_pow_left₀ hq hqle N
  have hmeasure : volume (tsupport g) ≤ volume (Set.Icc (-1 : ℝ) 1) :=
    MeasureTheory.measure_mono hsupp
  have hIccFinite : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    norm_num
  have hV : V ≤ 2 := by
    dsimp [V]
    calc
      (volume (tsupport g)).toReal ≤ (volume (Set.Icc (-1 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono hIccFinite hmeasure
      _ = 2 := by
        rw [Real.volume_Icc]
        norm_num
  have hVnonneg : 0 ≤ V := by
    dsimp [V]
    exact ENNReal.toReal_nonneg
  have hzero (xi : ℝ) : ‖g xi‖ ≤ B := by
    simpa only [iteratedDeriv_zero] using hprofile 0 zero_le xi
  have hNth (xi : ℝ) : ‖iteratedDeriv N g xi‖ ≤ B := hprofile N le_rfl xi
  have hscaledPoint (xi : ℝ) : q ^ N * ‖iteratedDeriv N g xi‖ ≤ B := by
    calc
      q ^ N * ‖iteratedDeriv N g xi‖ ≤ q ^ N * B :=
        mul_le_mul_of_nonneg_left (hNth xi) (pow_nonneg hq _)
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hqpow hB
      _ = B := by ring
  have hsup : sSup (Set.range fun xi : ℝ => ‖g xi‖) ≤ B := by
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    exact hzero xi
  have hderivSup :
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖) ≤ B / q ^ N := by
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    apply (le_div_iff₀ (pow_pos hqpos _)).2
    calc
      ‖iteratedDeriv N g xi‖ * q ^ N = q ^ N * ‖iteratedDeriv N g xi‖ := by ring
      _ ≤ B := hscaledPoint xi
  have hscaledSup : q ^ N *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖) ≤ B := by
    calc
      q ^ N * sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N g xi‖) ≤
          q ^ N * (B / q ^ N) :=
        mul_le_mul_of_nonneg_left hderivSup (pow_nonneg hq _)
      _ = B := by
        field_simp [ne_of_gt (pow_pos hqpos N)]
  have hprofileSup : M ≤ B := by
    dsimp [M]
    exact max_le hsup hscaledSup
  have hbracket : 0 ≤ bracketBump x ^ N := by
    rw [bracketBump]
    positivity
  have hMV : M * V ≤ B * 2 :=
    mul_le_mul hprofileSup hV hVnonneg hB
  have hdecay := aux_smoothDecay2_pointwise N hN g hg hcompact x
  change ‖FourierTransformInv.fourierInv g x‖ ≤
    (2 : ℝ) ^ (N + 2) * B * bracketBump x ^ N
  calc
    ‖FourierTransformInv.fourierInv g x‖ ≤
        (2 : ℝ) ^ N * M * V * bracketBump x ^ N := by
      simpa only [C_smoothDecay2, q, V, M] using hdecay
    _ = ((2 : ℝ) ^ N * bracketBump x ^ N) * (M * V) := by ring
    _ ≤ ((2 : ℝ) ^ N * bracketBump x ^ N) * (B * 2) :=
      mul_le_mul_of_nonneg_left hMV
        (mul_nonneg (pow_nonneg (by norm_num) N) hbracket)
    _ = ((2 : ℝ) ^ N * 2) * (B * bracketBump x ^ N) := by ring
    _ ≤ (2 : ℝ) ^ (N + 2) * (B * bracketBump x ^ N) := by
      apply mul_le_mul_of_nonneg_right
      · calc
          (2 : ℝ) ^ N * 2 = (2 : ℝ) ^ N * 2 ^ 1 := by norm_num
          _ = (2 : ℝ) ^ (N + 1) := by rw [← pow_add]
          _ ≤ (2 : ℝ) ^ (N + 2) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact mul_nonneg hB hbracket
    _ = (2 : ℝ) ^ (N + 2) * B * bracketBump x ^ N := by ring
end Auto
