-- Prove2me | solution 1 for key_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:07.570907+00:00
-- url     : https://prove2.me/submissions/d051eeb0-30d3-4db9-965f-1858c190beab

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_23.hex_6a.Thm_gradInner_self
public import Theorems.hex_c2.hex_55.Thm_DiskNice_green_second
public import Theorems.hex_40.hex_79.Thm_DiskNice_green_first
public import Theorems.hex_a2.hex_85.Thm_test_eq_zero_of_not_mem
public import Theorems.hex_f3.hex_a3.Thm_DiskNice_of_test
public import Theorems.hex_b5.hex_df.Thm_greenPot_test
public import Theorems.hex_47.hex_cd.Thm_formB_test_eq
public import Theorems.hex_32.hex_1d.Thm_formB_sq_le
public import Theorems.hex_ab.hex_8c.Thm_test_laplacian
public import Theorems.hex_2c.hex_03.Thm_test_mul_smooth
public import Theorems.hex_68.hex_f5.Thm_norm_weightLp_sq
public import Theorems.hex_45.hex_2e.Thm_massW_weight
public import Theorems.hex_02.hex_7b.Thm_dirichletEnergy_test
public import Theorems.hex_26.hex_a1.Thm_inner_greenOp_weightLp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    massW (fun η => a η ^ 2) ψ = ENNReal.ofReal (‖weightLp hw hψ‖ ^ 2) ∧
    dirichletEnergy ψ = ENNReal.ofReal (∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2) ∧
    ‖weightLp hw hψ‖ ^ 4 ≤ ⟪greenOp hw.meas hw.bound (weightLp hw hψ), weightLp hw hψ⟫_ℝ *
      ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2 ∧
    (ψ ≠ 0 → 0 < ‖weightLp hw hψ‖) := by
  refine ⟨massW_weight hw hψ, dirichletEnergy_test hψ, ?_, ?_⟩
  · set h := fun x => a x ^ 2 * ψ x
    have hh : h ∈ testFunctions (ball (0 : ℂ) 1) := test_mul_smooth hψ hw.smooth
    have hg := test_laplacian hψ
    have hψn := DiskNice.of_test hψ
    obtain ⟨hWh, hLh, -⟩ := greenPot_test hh
    obtain ⟨hWg, hLg, -⟩ := greenPot_test hg
    -- `‖f‖² = -B(Δψ, h)`
    have h1 : ‖weightLp hw hψ‖ ^ 2 = -formB (Laplacian.laplacian ψ) h := by
      rw [norm_weightLp_sq, formB_test_eq hh]
      have := hψn.green_second hWh
      have e1 : ∫ x in ball (0 : ℂ) 1, ψ x * Laplacian.laplacian (greenPot h) x =
          -∫ x in ball (0 : ℂ) 1, h x * ψ x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [hLh x hx]; ring
      have e2 : ∫ x in ball (0 : ℂ) 1, Laplacian.laplacian ψ x * greenPot h x =
          ∫ x in ball (0 : ℂ) 1, greenPot h x * Laplacian.laplacian ψ x := by
        congr 1; funext x; ring
      rw [e2]; linarith
    -- `∫ |∇ψ|² = B(Δψ, Δψ)`
    have h2 : ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2 =
        formB (Laplacian.laplacian ψ) (Laplacian.laplacian ψ) := by
      have e0 : ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2 =
          ∫ x in ball (0 : ℂ) 1, gradInner (fderiv ℝ ψ x) (fderiv ℝ ψ x) := by
        congr 1; funext x; rw [gradInner_self]
      rw [e0, hψn.green_first hψn, formB_test_eq hg]
      have := hψn.green_second hWg
      have e1 : ∫ x in ball (0 : ℂ) 1, ψ x * Laplacian.laplacian (greenPot
          (Laplacian.laplacian ψ)) x = -∫ x in ball (0 : ℂ) 1, ψ x * Laplacian.laplacian ψ x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        rw [hLg x hx]; ring
      have e2 : ∫ x in ball (0 : ℂ) 1, Laplacian.laplacian ψ x *
          greenPot (Laplacian.laplacian ψ) x = ∫ x in ball (0 : ℂ) 1,
            greenPot (Laplacian.laplacian ψ) x * Laplacian.laplacian ψ x := by
        congr 1; funext x; ring
      rw [e2]; linarith
    have hcs := formB_sq_le hg hh
    rw [inner_greenOp_weightLp, h2]
    have : ‖weightLp hw hψ‖ ^ 4 = (formB (Laplacian.laplacian ψ) h) ^ 2 := by
      rw [show ‖weightLp hw hψ‖ ^ 4 = (‖weightLp hw hψ‖ ^ 2) ^ 2 by ring, h1]; ring
    rw [this]; linarith
  · intro hψ0
    obtain ⟨z0, hz0⟩ : ∃ z0, ψ z0 ≠ 0 := by
      by_contra h; push_neg at h; exact hψ0 (funext h)
    have hz0b : z0 ∈ ball (0 : ℂ) 1 := by
      by_contra h; exact hz0 (test_eq_zero_of_not_mem hψ h)
    have hh : (fun x => a x ^ 2 * ψ x) ∈ testFunctions (ball (0 : ℂ) 1) :=
      test_mul_smooth hψ hw.smooth
    have hpos : 0 < ∫ x, (a x ^ 2 * ψ x) * ψ x :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z0)
        (hh.1.continuous.mul hψ.1.continuous) (hψ.2.1.mul_left)
        (fun x => by
          show 0 ≤ a x ^ 2 * ψ x * ψ x
          nlinarith [sq_nonneg (a x * ψ x)])
        (by
          have := hw.pos z0 hz0b
          positivity)
    have e : ∫ x in ball (0 : ℂ) 1, (a x ^ 2 * ψ x) * ψ x = ∫ x, (a x ^ 2 * ψ x) * ψ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [test_eq_zero_of_not_mem hψ hx]
    have h2 : 0 < ‖weightLp hw hψ‖ ^ 2 := by rw [norm_weightLp_sq, e]; exact hpos
    by_contra hle
    push_neg at hle
    have h0 : ‖weightLp hw hψ‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at h2; simp at h2
