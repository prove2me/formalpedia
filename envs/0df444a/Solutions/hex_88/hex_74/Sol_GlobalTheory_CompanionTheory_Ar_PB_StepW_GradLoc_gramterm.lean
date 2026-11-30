-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.gramterm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:52:47.533136+00:00
-- url     : https://prove2.me/submissions/f4f93bc6-b582-4661-9380-a32c3da8501b

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_4b.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_entry
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_detpos
import Theorems.hex_1c.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_lower
import Theorems.hex_39.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_diff
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_linearIndependent_mul_selM
import Theorems.hex_d2.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_mul_selM_apply
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_T_gram_matrix_sub_scalar_posSemidef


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
theorem _root_.solution : ∀ (N : ℕ) (S : Finset (Fin N)) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (G A : E → Matrix (Fin N) (Fin N) ℂ) (u : E) (b a₀ Cst r : ℝ), 1 ≤ b → 0 < a₀ → 1 ≤ r → (∀ p q, DifferentiableAt ℝ (fun y => G y p q) u) → (∀ p q, DifferentiableAt ℝ (fun y => A y p q) u) → (∀ᶠ y in nhds u, (G y).PosDef ∧ (A y).det ≠ 0) → (((r ^ Cst : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - G u).PosSemidef → (((r ^ Cst : ℝ) : ℂ) • G u - 1).PosSemidef → (∀ p q, ‖fderiv ℝ (fun y => G y p q) u‖ ≤ b * r ^ |Cst| * Real.exp (r / 2)) → (∀ p q, ‖A u p q‖ ≤ b ∧ ‖fderiv ℝ (fun y => A y p q) u‖ ≤ b) → ((A u)ᴴ * A u - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef → DifferentiableAt ℝ (fun y => Real.log ((A y * selM S)ᴴ * G y * (A y * selM S)).det.re) u ∧ ‖fderiv ℝ (fun y => Real.log ((A y * selM S)ᴴ * G y * (A y * selM S)).det.re) u‖ ≤ 3 * (N : ℝ) ^ 4 * b ^ 3 * r ^ (4 * |Cst|) * Real.exp (r / 2) / a₀ := by
  intro N S E _ _ G A u b a₀ Cst r hb ha hr hGd hAd hev hs1 hs2 hGb hAb hAa
  have hr0 : 0 < r := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = r ^ Cst := ⟨_, rfl⟩
  rw [← htdef] at hs1 hs2
  have ht0 : 0 < t := htdef ▸ Real.rpow_pos_of_pos hr0 _
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = r ^ |Cst| := ⟨_, rfl⟩
  have htR : t ≤ R := by
    rw [htdef, hRdef]; exact Real.rpow_le_rpow_of_exponent_le hr (le_abs_self _)
  have hR1 : 1 ≤ R := hRdef ▸ Real.one_le_rpow hr (abs_nonneg _)
  have hR4 : r ^ (4 * |Cst|) = R ^ 4 := by
    rw [hRdef, mul_comm, Real.rpow_mul hr0.le]
    exact_mod_cast Real.rpow_natCast (r ^ |Cst|) 4
  rw [hR4]
  rw [← hRdef] at hGb
  obtain ⟨Ex, hEx⟩ : ∃ Ex : ℝ, Ex = Real.exp (r / 2) := ⟨_, rfl⟩
  rw [← hEx] at hGb ⊢
  have hE1 : 1 ≤ Ex := hEx ▸ Real.one_le_exp (by linarith)
  have hGp : (G u).PosDef := hev.self_of_nhds.1
  have hGe : ∀ p q, ‖G u p q‖ ≤ t := entry N (G u) t hGp.posSemidef hs1
  have hVa : ∀ y a c, (A y * selM S) a c = A y a (S.orderEmbOfFin rfl c) := fun y a c =>
    GramPot.mul_selM_apply _ S a c
  have hVd : ∀ p q, DifferentiableAt ℝ (fun y => (A y * selM S) p q) u := fun p q => by
    simp only [hVa]; exact hAd _ _
  have hlow := lower N S (G u) (A u) t a₀ ht0 hs2 hAa
  have ha' : 0 < a₀ / t := div_pos ha ht0
  have hdet := detpos _ _ _ ha' hlow
  refine ⟨diff N S.card E G (fun y => A y * selM S) u hGd hVd hdet.ne', ?_⟩
  have hb0 : 0 < b := by linarith
  have hP : 0 < b * R := by positivity
  have hPQ : b * R ≤ b * R * Ex := le_mul_of_one_le_right hP.le hE1
  have hbR : b ≤ b * R := le_mul_of_one_le_right hb0.le hR1
  have hmain := GlobalTheory.T.gram_matrix_sub_scalar_posSemidef N S.card E G (fun y => A y * selM S) u (a₀ / t) (b * R) (b * R * Ex) ha' hP hPQ
    hGd hVd (hev.mono fun y hy => ⟨hy.1, GramPot.linearIndependent_mul_selM hy.2 S⟩) hlow
    (fun p q => ⟨(hGe p q).trans (htR.trans (le_mul_of_one_le_left (by linarith) hb)), hGb p q⟩)
    (fun p q => ⟨by
        show ‖(A u * selM S) p q‖ ≤ _
        rw [hVa]; exact (hAb _ _).1.trans hbR, by
        simp only [hVa]
        exact (hAb _ _).2.trans (hbR.trans hPQ)⟩)
  refine hmain.trans ?_
  have hk : (S.card : ℝ) ≤ N := by
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hk2 : (S.card : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have : (S.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
    nlinarith [sq_nonneg ((N : ℝ) ^ 2 )]
  have e1 : 3 * (S.card : ℝ) ^ 2 * (N : ℝ) ^ 2 * (b * R) ^ 2 * (b * R * Ex) / (a₀ / t) =
      3 * ((S.card : ℝ) ^ 2 * (N : ℝ) ^ 2) * b ^ 3 * (R ^ 3 * t) * Ex / a₀ := by
    field_simp
  have e2 : 3 * (N : ℝ) ^ 4 * b ^ 3 * R ^ 4 * Ex / a₀ = 3 * (N : ℝ) ^ 4 * b ^ 3 * (R ^ 3 * R) * Ex / a₀ := by ring
  rw [e1, e2]
  gcongr
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
