-- Prove2me | solution 1 for BookProof.HalfLineLimitCircle.hlKin_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T02:35:34.029+00:00
-- url     : https://prove2.me/submissions/c446eaf5-b1c1-42ad-95d0-08893cd447b0

-- Generated from ChapterHalfLineLimitCircle.lean — solution of BookProof.HalfLineLimitCircle.hlKin_symmetricOn
import Mathlib
import Definitions.hex_54.hex_f4.Def_ChapterHalfLineLimitCircle
import Theorems.hex_47.hex_a0.Thm_BookProof_HalfLineLimitCircle_hlKin_coeFn
import Theorems.hex_08.hex_12.Thm_BookProof_HalfLineLimitCircle_integral_deriv2_mul
import Theorems.hex_b3.hex_55.Thm_BookProof_HalfLineLimitCircle_inner_eq_integral
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HalfLineLimitCircle




open MeasureTheory Set BookProof.FarisLavine

noncomputable section

local notation "smoothTop" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 1000000 in
theorem solution : SymmetricOn hlCore hlKin := by

  intro x y
  obtain ⟨f, rfl⟩ := hlEquiv.surjective x
  obtain ⟨g, rfl⟩ := hlEquiv.surjective y
  simp only [hlEquiv_coe]
  rw [inner_eq_integral (hlKin_coeFn f) (testIncl_coeFn g),
    inner_eq_integral (testIncl_coeFn f) (hlKin_coeFn g)]
  have hibp := integral_deriv2_mul (f : ℝ → ℂ) f.2 (g : ℝ → ℂ) (contDiff_of_mem_testSpace g.2)
  simp only [map_neg, neg_mul, mul_neg, integral_neg]
  rw [hibp]
