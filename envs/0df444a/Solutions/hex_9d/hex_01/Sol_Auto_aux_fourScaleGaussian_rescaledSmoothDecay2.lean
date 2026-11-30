-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_rescaledSmoothDecay2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:17.523841+00:00
-- url     : https://prove2.me/submissions/a4c66d7e-ea83-42ca-87e2-13ea2a9f4274

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8b.hex_5b.Thm_Auto_smoothDecay2
public import Theorems.hex_92.hex_a6.Thm_Auto_aux_inverseFourier_comp_mul_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 2 ≤ N) (q : ℝ → ℂ)
    (hq : ContDiff ℝ N q) (hsupp : tsupport q ⊆ Set.Icc (-1 : ℝ) 1)
    (A B a : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : ∀ xi : ℝ, ‖q xi‖ ≤ A)
    (hNth : ∀ xi : ℝ, ((2 * Real.pi)⁻¹ : ℝ) ^ N * ‖iteratedDeriv N q xi‖ ≤ B)
    (ha : 0 < a) :
    MemW0 (FourierTransformInv.fourierInv (fun xi : ℝ => q (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv (fun xi : ℝ => q (a * xi)) x‖ ≤
        2 * C_smoothDecay2 N * max A B * scaledBracketBump N a x := by
  have _hB := hB
  let Q : ℝ → ℂ := fun xi => q (a * xi)
  let V : ℝ := (volume (tsupport q)).toReal
  let P : ℝ := max (sSup (Set.range fun xi : ℝ => ‖q xi‖))
    (((2 * Real.pi)⁻¹ : ℝ) ^ N *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N q xi‖))
  have hqcompact : HasCompactSupport q :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hQcont : ContDiff ℝ N Q := by
    dsimp [Q]
    exact hq.comp (by fun_prop)
  have hQcompact : HasCompactSupport Q := by
    simpa only [Q, smul_eq_mul] using hqcompact.comp_smul (ne_of_gt ha)
  have hqmem : MemW0 (FourierTransformInv.fourierInv Q) :=
    (smoothDecay2 N hN Q hQcont hQcompact).1
  refine ⟨hqmem, ?_⟩
  have hqscale : 0 < ((2 * Real.pi)⁻¹ : ℝ) := by positivity
  have hs0 : sSup (Set.range fun xi : ℝ => ‖q xi‖) ≤ A := by
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    exact hzero xi
  have hsN : sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N q xi‖) ≤
      B / ((2 * Real.pi)⁻¹ : ℝ) ^ N := by
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    apply (le_div_iff₀ (pow_pos hqscale _)).2
    calc
      ‖iteratedDeriv N q xi‖ * ((2 * Real.pi)⁻¹ : ℝ) ^ N =
          ((2 * Real.pi)⁻¹ : ℝ) ^ N * ‖iteratedDeriv N q xi‖ := by ring
      _ ≤ B := hNth xi
  have hsN' : ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N q xi‖) ≤ B := by
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ N *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv N q xi‖) ≤
          ((2 * Real.pi)⁻¹ : ℝ) ^ N *
            (B / ((2 * Real.pi)⁻¹ : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_left hsN (pow_nonneg hqscale.le _)
      _ = B := by field_simp [ne_of_gt (pow_pos hqscale N)]
  have hP : P ≤ max A B := by
    dsimp [P]
    exact max_le (hs0.trans (le_max_left _ _)) (hsN'.trans (le_max_right _ _))
  have hmeasure : volume (tsupport q) ≤ volume (Set.Icc (-1 : ℝ) 1) :=
    MeasureTheory.measure_mono hsupp
  have hIccFinite : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    norm_num
  have hV : V ≤ 2 := by
    dsimp [V]
    calc
      (volume (tsupport q)).toReal ≤ (volume (Set.Icc (-1 : ℝ) 1)).toReal :=
        ENNReal.toReal_mono hIccFinite hmeasure
      _ = 2 := by rw [Real.volume_Icc]; norm_num
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hPV : P * V ≤ max A B * 2 :=
    mul_le_mul hP hV hV0 hM0
  intro x
  have hC : 0 ≤ C_smoothDecay2 N := by
    rw [C_smoothDecay2]
    positivity
  have hbracket : 0 ≤ bracketBump (a⁻¹ * x) ^ N := by
    rw [bracketBump]
    positivity
  have hbase : ‖FourierTransformInv.fourierInv q (a⁻¹ * x)‖ ≤
      2 * C_smoothDecay2 N * max A B * bracketBump (a⁻¹ * x) ^ N := by
    have hdecay := (smoothDecay2 N hN q hq hqcompact).2 (a⁻¹ * x)
    change ‖FourierTransformInv.fourierInv q (a⁻¹ * x)‖ ≤
      C_smoothDecay2 N * P * V * bracketBump (a⁻¹ * x) ^ N at hdecay
    calc
      ‖FourierTransformInv.fourierInv q (a⁻¹ * x)‖ ≤
          C_smoothDecay2 N * P * V * bracketBump (a⁻¹ * x) ^ N := hdecay
      _ = (C_smoothDecay2 N * bracketBump (a⁻¹ * x) ^ N) * (P * V) := by ring
      _ ≤ (C_smoothDecay2 N * bracketBump (a⁻¹ * x) ^ N) * (max A B * 2) :=
        mul_le_mul_of_nonneg_left hPV (mul_nonneg hC hbracket)
      _ = 2 * C_smoothDecay2 N * max A B * bracketBump (a⁻¹ * x) ^ N := by ring
  rw [show FourierTransformInv.fourierInv Q x =
      FourierTransformInv.fourierInv (fun xi : ℝ => q (a * xi)) x by rfl,
    aux_inverseFourier_comp_mul_pos q a x ha, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ha.le)]
  calc
    a⁻¹ * ‖FourierTransformInv.fourierInv q (a⁻¹ * x)‖ ≤
        a⁻¹ * (2 * C_smoothDecay2 N * max A B * bracketBump (a⁻¹ * x) ^ N) :=
      mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr ha.le)
    _ = 2 * C_smoothDecay2 N * max A B * scaledBracketBump N a x := by
      simp only [scaledBracketBump, bracketBump]
      ring
end Auto
