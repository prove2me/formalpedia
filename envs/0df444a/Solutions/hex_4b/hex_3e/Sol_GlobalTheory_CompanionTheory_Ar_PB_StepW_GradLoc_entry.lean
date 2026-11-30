-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:51.835112+00:00
-- url     : https://prove2.me/submissions/cea6a784-a78b-44fc-a04a-3ae8fac48712

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (N : ℕ) (G : Matrix (Fin N) (Fin N) ℂ) (t : ℝ), G.PosSemidef → (((t : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - G).PosSemidef → ∀ p q, ‖G p q‖ ≤ t := by
  intro N G t hG hT p q
  have hd : ∀ a, (G a a).re ≤ t := fun a => by
    have h := hT.diag_nonneg (i := a)
    have h' : (0 : ℂ) ≤ ((t : ℝ) : ℂ) - G a a := by
      simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq] using h
    have := (Complex.le_def.1 h').1
    simpa using this
  have hdn : ∀ a, (G a a).im = 0 ∧ 0 ≤ (G a a).re := fun a => by
    have h := Complex.le_def.1 (hG.diag_nonneg (i := a))
    exact ⟨by simpa using h.2.symm, by simpa using h.1⟩
  have hdet := (hG.submatrix ![p, q]).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hqp : G q p = star (G p q) := (hG.1.apply q p).symm
  rw [hqp] at hdet
  have hre := (Complex.le_def.1 hdet).1
  have hmul : G p q * star (G p q) = ((‖G p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul] at hre
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.zero_re, (hdn p).1, (hdn q).1] at hre
  have ht0 : 0 ≤ t := (hdn p).2.trans (hd p)
  have hsq : ‖G p q‖ ^ 2 ≤ t ^ 2 := by
    have := mul_le_mul (hd p) (hd q) (hdn q).2 ht0
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht0 two_ne_zero).1 hsq
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
