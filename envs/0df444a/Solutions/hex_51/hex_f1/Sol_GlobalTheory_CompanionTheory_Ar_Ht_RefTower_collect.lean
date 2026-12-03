-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefTower.collect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:19:56.77904+00:00
-- url     : https://prove2.me/submissions/56ec18be-6ea3-4fff-ac97-31b25963f806

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefTower
theorem _root_.solution {C C₁ G s b l x y H a : ℝ} (hC₁ : 1 ≤ C₁) (hG : 0 ≤ G) (hs : 0 < s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hx : -C₁ ≤ x) (ha : 0 ≤ a) (hal : a ≤ G)
    (hy : -(C₁ * Real.log (2 + C₁ + x)) - C₁ ≤ y)
    (hH : (-(C * l) - C) - (a + |s|) * (C * b) ≤ H - (y + s * x)) :
    s * x - (C₁ + |C| * (G + 2) + 1) * Real.log (2 + (C₁ + |C| * (G + 2) + 1) + x) -
      (C₁ + |C| * (G + 2) + 1) * l - (C₁ + |C| * (G + 2) + 1) * b - (C₁ + |C| * (G + 2) + 1) ≤ H := by
  have hsabs : |s| = s := abs_of_pos hs
  have hCabs : C ≤ |C| := le_abs_self C
  have hCnn : 0 ≤ |C| := abs_nonneg C
  obtain ⟨D, hD⟩ : ∃ D, D = C₁ + |C| * (G + 2) + 1 := ⟨_, rfl⟩
  rw [← hD]
  have hG2 : |C| ≤ |C| * (G + 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G + 2) hCnn]
  have hCD : C₁ ≤ D := by rw [hD]; nlinarith
  have hCD' : |C| ≤ D := by rw [hD]; nlinarith
  have hC1C : C₁ + C ≤ D := by rw [hD]; nlinarith
  have hx2 : 0 < 2 + C₁ + x := by linarith
  have hlog1 : 0 ≤ Real.log (2 + C₁ + x) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (2 + C₁ + x) ≤ Real.log (2 + D + x) := Real.log_le_log hx2 (by linarith)
  have hlogterm : C₁ * Real.log (2 + C₁ + x) ≤ D * Real.log (2 + D + x) :=
    mul_le_mul hCD hlog2 hlog1 (by linarith)
  have h1 : C * l ≤ D * l := mul_le_mul_of_nonneg_right (by linarith) hl
  have haC : (a + s) * C ≤ D := by
    have e1 : (a + s) * C ≤ (a + s) * |C| := mul_le_mul_of_nonneg_left hCabs (by linarith)
    have e2 : (a + s) * |C| ≤ (G + 1) * |C| := mul_le_mul_of_nonneg_right (by linarith) hCnn
    have e3 : (G + 1) * |C| ≤ D := by rw [hD]; nlinarith
    linarith
  have h2 : (a + |s|) * (C * b) ≤ D * b := by
    rw [hsabs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right haC hb
  linarith
end GlobalTheory.CompanionTheory.Ar.Ht.RefTower
