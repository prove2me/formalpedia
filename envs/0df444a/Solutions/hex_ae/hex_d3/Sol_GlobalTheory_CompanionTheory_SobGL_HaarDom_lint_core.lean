-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.HaarDom.lint_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:22:40.768872+00:00
-- url     : https://prove2.me/submissions/49998584-2041-4508-8ec8-8d61e80267db

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_77.hex_83.Def_GroundTheory_AutomorphicForms_RealGroupsHaar
import Definitions.hex_c4.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparison
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_CompanionTheory_SobGL_HaarDom_lint_chart
import Theorems.hex_ed.hex_69.Thm_GlobalTheory_CompanionTheory_SobGL_HaarDom_lint_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.HaarDom
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped GroundTheory.Automorphic ENNReal
namespace GlobalTheory.CompanionTheory.SobGL.HaarDom
theorem _root_.solution {n : ℕ} (g : Mat n → ℝ≥0∞) (Q : Set (Idx n → ℝ)) (S : Set (G n)) (hS : IsCompact S)
    (h : ∀ t ∈ Q, ∃ y ∈ S, y.val = 1 + cm t) (B : ℝ) (hB0 : 0 < B)
    (hB : ∀ y ∈ S, (‖(y : Mat n).det‖ ^ 2) ^ n ≤ B) :
    ∫⁻ t in Q, g (1 + cm t) ≤
      ENNReal.ofReal B * ∫⁻ y in S, g y.val ∂(GroundTheory.Automorphic.haarGLComplex (mu0 n)) := by
  have hV : MeasurableSet (Units.val '' S) :=
    (hS.image Units.continuous_val).isClosed.measurableSet
  rw [lint_chart, lint_haar g S hS.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ x in aH n '' Q, g x ∂(mu0 n) ≤ ∫⁻ x in Units.val '' S, g x ∂(mu0 n) := by
        refine lintegral_mono_set ?_
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨y, hy, e⟩ := h t ht
        exact ⟨y, hy, e⟩
    _ ≤ _ := by
        refine setLIntegral_mono' hV ?_
        rintro _ ⟨y, hy, rfl⟩
        have hd : (y : Mat n).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
        have hpos : 0 < (‖(y : Mat n).det‖ ^ 2) ^ n := by positivity
        have h1 : 1 ≤ ENNReal.ofReal B * GroundTheory.Automorphic.haarDensityGLComplex (y : Mat n) := by
          rw [GroundTheory.Automorphic.haarDensityGLComplex, ← ENNReal.ofReal_mul hB0.le,
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Fintype.card_fin, inv_pow, ← div_eq_mul_inv, one_le_div hpos]
          exact hB y hy
        calc g y.val = 1 * g y.val := (one_mul _).symm
          _ ≤ (ENNReal.ofReal B * GroundTheory.Automorphic.haarDensityGLComplex (y : Mat n)) * g y.val := by
              gcongr
          _ = _ := mul_assoc _ _ _
end GlobalTheory.CompanionTheory.SobGL.HaarDom
