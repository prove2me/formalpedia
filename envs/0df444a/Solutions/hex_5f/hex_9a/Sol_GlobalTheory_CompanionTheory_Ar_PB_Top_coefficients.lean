-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Top.coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:28:12.630818+00:00
-- url     : https://prove2.me/submissions/ab0c2916-8fdc-4cdf-914c-96820f7f17e5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_c2.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependenceStatement
import Definitions.hex_ca.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNextStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_64.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbsCoeffProdXLeOne
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_70.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_Coefficients
import Theorems.hex_3a.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Top_abs_limNum_sub_le
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_formPoly_isHomogeneous_and_eval
import Theorems.hex_ee.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_PB_formPoly_sub_bound
import Theorems.hex_f4.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_PB_poly_s_zero
import Theorems.hex_9f.hex_63.Thm_GlobalTheory_T_agreement_positive
import Theorems.hex_07.hex_3a.Thm_GlobalTheory_T_realisation_height_independence
import Theorems.hex_02.hex_d0.Thm_GlobalTheory_T_weighted_polynomial_homogeneous_coeff_bound
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Top
namespace GlobalTheory.CompanionTheory.Ar.PB.Top
theorem _root_.solution : Coefficients := by
  intro hI D N Ψ _ S thH hth
  obtain ⟨C₂', hC⟩ := GlobalTheory.T.realisation_height_independence hI D (Option (Ψ × Fin N)) S thH hth
  obtain ⟨Cst, hW, hWS⟩ := GlobalTheory.T.weighted_polynomial_homogeneous_coeff_bound Ψ N (D + 1)
  have ht : 0 < S.t₀ := (S.reg none).1
  refine ⟨Cst * ((Fintype.card (Option (Ψ × Fin N)) : ℝ) ^ (D + 1)) * C₂',
    fun II hII K _ ι _ P Re => ?_⟩
  obtain ⟨C₃, s₀, -, hag⟩ := GlobalTheory.T.agreement_positive hI D (Option (Ψ × Fin N)) S 0 ht
  have hPB : ∀ R : Realis S P, R.PBs II = toWtS (formPoly (D + 1) (R.limNum II)) := fun R => rfl
  have hPBwt : ∀ R : Realis S P,
      R.PBwt II = toWt (formPoly (D + 1) fun w => R.limNum II (some ∘ w)) := fun R => rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hPB]
    exact (hWS _ 0 (formPoly_isHomogeneous_and_eval _ _ _).1).1
  · rw [hPBwt]
    exact (hW _ 0 (formPoly_isHomogeneous_and_eval _ _ _).1).1
  · rw [hPB, hPBwt]
    exact (poly_s_zero Ψ N (D + 1)).1 _
  · intro Re' T α H hdeg hT hH hpot hvc hnef
    have hb := hC II hII K ι P Re Re' T α H hdeg hT hH hpot hvc hnef
    have hlim : ∀ w, |Re.limNum II w - Re'.limNum II w| ≤ C₂' * ∑ p ∈ T, α p * Real.log p :=
      fun w => abs_limNum_sub_le Re Re' II w _ ht ((hag II hII K ι P Re).1 w)
        ((hag II hII K ι P Re').1 w) fun t h0 h1 => hb t h0 h1 w
    have hB0 : 0 ≤ C₂' * ∑ p ∈ T, α p * Real.log p := (abs_nonneg _).trans (hlim fun _ => none)
    have hcard : ((Fintype.card (Ψ × Fin N) : ℝ)) ^ (D + 1) * (C₂' * ∑ p ∈ T, α p * Real.log p) ≤
        ((Fintype.card (Option (Ψ × Fin N)) : ℝ)) ^ (D + 1) * (C₂' * ∑ p ∈ T, α p * Real.log p) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hB0
      rw [Fintype.card_option]
      push_cast
      linarith
    constructor
    · have hhom := ((formPoly_isHomogeneous_and_eval (Option (Ψ × Fin N)) (D + 1) (Re.limNum II)).1).sub
        ((formPoly_isHomogeneous_and_eval (Option (Ψ × Fin N)) (D + 1) (Re'.limNum II)).1)
      have hco : ∀ m, |coeff m (formPoly (D + 1) (Re.limNum II) - formPoly (D + 1) (Re'.limNum II))| ≤
          ((Fintype.card (Option (Ψ × Fin N)) : ℝ)) ^ (D + 1) * (C₂' * ∑ p ∈ T, α p * Real.log p) :=
        fun m => by
          rw [coeff_sub]
          exact (formPoly_sub_bound _ _ _ _ _ hlim).1 m
      intro m
      rw [hPB, hPB, ← coeff_sub, ← map_sub]
      calc _ ≤ Cst * (((Fintype.card (Option (Ψ × Fin N)) : ℝ)) ^ (D + 1) *
            (C₂' * ∑ p ∈ T, α p * Real.log p)) := (hWS _ _ hhom).2 hco m
        _ = _ := by ring
    · have hhom := ((formPoly_isHomogeneous_and_eval (Ψ × Fin N) (D + 1)
          (fun w => Re.limNum II (some ∘ w))).1).sub
        ((formPoly_isHomogeneous_and_eval (Ψ × Fin N) (D + 1) (fun w => Re'.limNum II (some ∘ w))).1)
      have hco : ∀ m, |coeff m (formPoly (D + 1) (fun w => Re.limNum II (some ∘ w)) -
          formPoly (D + 1) (fun w => Re'.limNum II (some ∘ w)))| ≤
          ((Fintype.card (Option (Ψ × Fin N)) : ℝ)) ^ (D + 1) * (C₂' * ∑ p ∈ T, α p * Real.log p) :=
        fun m => by
          rw [coeff_sub]
          exact ((formPoly_sub_bound _ _ _ _ _ fun w => hlim (some ∘ w)).1 m).trans hcard
      intro m
      rw [hPBwt, hPBwt, ← coeff_sub, ← map_sub]
      calc _ ≤ Cst * (((Fintype.card (Option (Ψ × Fin N)) : ℝ)) ^ (D + 1) *
            (C₂' * ∑ p ∈ T, α p * Real.log p)) := (hW _ _ hhom).2 hco m
        _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.PB.Top
