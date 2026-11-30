-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:33:20.508282+00:00
-- url     : https://prove2.me/submissions/edc65cbf-13eb-42ff-aec7-5c19ca856598

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_4c.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_C_zero_b41b49555e2b
import Theorems.hex_db.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_X_single_975289589ee1
import Theorems.hex_c4.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_add_95ee52bfb1b9
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_8a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_one_0a1e8350c35d
import Theorems.hex_21.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_zero_c322b3967d06
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) {c : Ω} (hc : c ∈ blockFnField y) :
    ∃ (d : K → ℕ) (g h : MRing ι), IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval y h ≠ 0 ∧
      aeval y g = c * aeval y h := by
  have zero_rep : ∃ (d : K → ℕ) (g h : MRing ι), IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval y h ≠ 0 ∧
      aeval y g = (0 : Ω) * aeval y h :=
    ⟨0, 0, 1, isMultiHomog_zero 0, isMultiHomog_one, by simp, by simp⟩
  unfold blockFnField at hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, q, hpq, rfl⟩ := hx
    by_cases hq : y q = 0
    · rw [hq, div_zero]; exact zero_rep
    · refine ⟨_, X p, X q, isMultiHomog_X_single p, ?_, by simpa using hq, ?_⟩
      · rw [hpq]; exact isMultiHomog_X_single q
      · simp [div_mul_cancel₀ _ hq]
  | algebraMap r =>
    refine ⟨0, C r.num, C (r.den : ℤ), isMultiHomog_C_zero _, isMultiHomog_C_zero _, ?_, ?_⟩
    · simpa using r.den_nz
    · simp only [aeval_C]
      have h0 : (r.den : Ω) ≠ 0 := by exact_mod_cast r.den_nz
      have h1 : algebraMap ℚ Ω r = (r.num : Ω) / (r.den : Ω) := by
        conv_lhs => rw [← Rat.num_div_den r]
        simp
      rw [h1]
      simp [div_mul_cancel₀ _ h0]
  | add a b _ _ ha hb =>
    obtain ⟨d, g, h, hg, hh, hy, he⟩ := ha
    obtain ⟨d', g', h', hg', hh', hy', he'⟩ := hb
    refine ⟨d + d', g * h' + g' * h, h * h', isMultiHomog_add (isMultiHomog_mul hg hh') ?_,
      isMultiHomog_mul hh hh', ?_, ?_⟩
    · rw [add_comm d d']; exact isMultiHomog_mul hg' hh
    · rw [map_mul]; exact mul_ne_zero hy hy'
    · simp only [map_add, map_mul, he, he']; ring
  | inv a _ ha =>
    by_cases h0 : a = 0
    · rw [h0, _root_.inv_zero]; exact zero_rep
    obtain ⟨d, g, h, hg, hh, hy, he⟩ := ha
    refine ⟨d, h, g, hh, hg, by rw [he]; exact mul_ne_zero h0 hy, ?_⟩
    rw [he]
    field_simp
  | mul a b _ _ ha hb =>
    obtain ⟨d, g, h, hg, hh, hy, he⟩ := ha
    obtain ⟨d', g', h', hg', hh', hy', he'⟩ := hb
    refine ⟨d + d', g * g', h * h', isMultiHomog_mul hg hg', isMultiHomog_mul hh hh', ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hy hy'
    · simp only [map_mul, he, he']; ring
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
