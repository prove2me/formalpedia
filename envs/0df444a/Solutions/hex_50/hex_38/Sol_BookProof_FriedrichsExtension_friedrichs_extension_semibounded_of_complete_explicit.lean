-- Prove2me | solution 1 for BookProof.FriedrichsExtension.friedrichs_extension_semibounded_of_complete_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:13:45.131068+00:00
-- url     : https://prove2.me/submissions/99e9df64-13ad-41e1-8621-612f5de3bac5

-- Corrected statement of BookProof.FriedrichsExtension.friedrichs_extension_of_semibounded_below.
-- The retired node's target silently dropped the hypothesis this statement needs
-- (see its description); here the hypothesis is an explicit binder of the theorem
-- below, so a re-export cannot lose it.  Source of record:
-- timepiece/BookProof/Toolbox/ChapterFriedrichsExtension.lean (Lean 4.28) and timepiece331/BookProof/ChapterFriedrichsExtension/Part2.lean (Lean 4.33.1).
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Theorems.hex_21.hex_3d.Thm_BookProof_FriedrichsExtension_friedrichs_extension_exists_complete
open BookProof.FriedrichsExtension



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution {D : Submodule ℂ F} [CompleteSpace F] (H : D →ₗ[ℂ] F) (hdense : Dense (D : Set F)) (hsym : SymmetricOn D H) (c : ℝ) (hbelow : ∀ x : D, -c * ‖(x : F)‖ ^ 2 ≤ quadForm H x) : ∃ (Dom : Submodule ℂ F) (A : Dom →ₗ[ℂ] F), IsSemiboundedSelfAdjointExtension c H A := by
  let K : D →ₗ[ℂ] F := H + (c : ℂ) • D.subtype
  have hKsym : SymmetricOn D K := by
    intro x y
    simp [K, inner_add_left, inner_add_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      hsym x y]
  have hKform (x : D) : quadForm K x = quadForm H x + c * ‖(x : F)‖ ^ 2 := by
    simp [K, quadForm, inner_add_right, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hKpos (x : D) : 0 ≤ quadForm K x := by
    rw [hKform]
    linarith [hbelow x]
  obtain ⟨Dom, A, hext, hAsym, hApos, hAadj⟩ :=
    BookProof.FriedrichsExtension.friedrichs_extension_exists_complete { dom := D, op := K, sym := hKsym, pos := hKpos } hdense
  let B : Dom →ₗ[ℂ] F := A - (c : ℂ) • Dom.subtype
  refine ⟨Dom, B, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hx, hAx⟩ := hext x
    refine ⟨hx, ?_⟩
    change A ⟨(x : F), hx⟩ - (c : ℂ) • (x : F) = H x
    rw [hAx]
    simp [K]
  · intro x y
    simp [B, inner_sub_left, inner_sub_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      hAsym x y]
  · intro y
    have hBform : quadForm B y = quadForm A y - c * ‖(y : F)‖ ^ 2 := by
      simp [B, quadForm, inner_sub_right, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [hBform]
    linarith [hApos y]
  · intro w u hw
    have hwa : ∀ v : Dom,
        (inner ℂ (A v) w : ℂ) = inner ℂ (v : F) (u + (c : ℂ) • w) := by
      intro v
      calc
        (inner ℂ (A v) w : ℂ)
            = inner ℂ (B v) w + (c : ℂ) * inner ℂ (v : F) w := by
                simp [B, inner_sub_left, inner_smul_left_eq_smul, Algebra.smul_def]
        _ = inner ℂ (v : F) (u + (c : ℂ) • w) := by
              rw [hw v, inner_add_right, inner_smul_right]
    obtain ⟨hwDom, hAw⟩ := hAadj w (u + (c : ℂ) • w) hwa
    refine ⟨hwDom, ?_⟩
    change A ⟨w, hwDom⟩ - (c : ℂ) • w = u
    rw [hAw]
    simp
