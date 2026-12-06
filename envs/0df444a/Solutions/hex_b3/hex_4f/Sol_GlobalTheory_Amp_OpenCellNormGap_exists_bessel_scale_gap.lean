-- Prove2me | solution 1 for GlobalTheory.Amp.OpenCellNormGap.exists_bessel_scale_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:21.557879+00:00
-- url     : https://prove2.me/submissions/ecdec416-79b2-438b-b137-df951bc6bb21

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBound
import Definitions.hex_74.hex_89.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapExistsFunctionalStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HcParamSubIntegral
import Definitions.hex_e7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataBothAmplitudeSidesStatement
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacterStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralAmplitudeNormSqBigCellGapStatement
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqSmulNormalisedAmplitudeLargeGapStatement
import Definitions.hex_07.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedBesselMapsAnyScalePieriConstantsStatement
import Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumDegreeEqMulFormalDegreeGapStatement
import Definitions.hex_c4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OpenCellAmplitudeNormEqConstDivDegreeLargeGap
import Theorems.hex_1b.hex_93.Thm_GlobalTheory_T_exists_unitaryTorus_scale_besselCharacter
import Theorems.hex_77.hex_55.Thm_GlobalTheory_T_isBesselMap_conj_iff_and_besselFn_eq_rankOne
import Theorems.hex_4e.hex_93.Thm_Gp91_GlobalTheory_T_bessel_gap_exists_functional
import Theorems.hex_62.hex_2c.Thm_P2M_PI_HwUniqW_inv_mul_UH__9fc24965c5a2
import Theorems.hex_97.hex_9f.Thm_PI_HwUniqW_inv_mem_UH
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.OpenCellNormGap
open GlobalTheory.Amp.OpenCellNorm
theorem solution (hH : GlobalTheory.GapIn.Hyp) {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] {z : Fin (2 * r + k + 1) → ℂ}
    {π : MatKR k r → (Wp →L[ℂ] Wp)} {u : ℕ → ℝ} {c : ℂ} {μW μN μG νq : Measure (Mt k r)} (hc : c ≠ 0)
    (hS : SideG k r z π u μW μN μG νq) {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} {h : ℝ}
    (R : Rep k r) (hR : R.IsDS ε mu) (hU : Formalism.MainNotions.S.IsURepOn (GG k r) R.σ) (hg : GapAtLeast ε mu h)
    (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h) :
    ∃ l : R.H → Wp, PI.BesselMapUniq.IsBesselMapSm (k := k) (r := r) z (psi k r z c) R.σ π l ∧
      ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be z c π R.σ μW μN x v = (innerSL ℂ (l v)).smulRight (l x) := by
  obtain ⟨t, ht, hN, hz, -⟩ := GlobalTheory.T.exists_unitaryTorus_scale_besselCharacter k r c hc
  obtain ⟨-, hW, hψ⟩ := hz z hS.1
  obtain ⟨hS', hm⟩ := GlobalTheory.T.isBesselMap_conj_iff_and_besselFn_eq_rankOne hH k r Wp z π u c μW μN μG νq t ht hN hW hψ hS
  have hRG : R.IsDG ε mu := ⟨hR.1, hR.2, ⟨h, hg, hok⟩⟩
  obtain ⟨l₁, hl⟩ := Gp91.GlobalTheory.T.bessel_gap_exists_functional hH.1 k r ε mu h R Wp _ _ _ _ _ _ _ hRG hg hok hS'
  obtain ⟨h1, h2⟩ := hm R hU
  refine ⟨fun v => l₁ (R.σ t⁻¹ v), (h1 _).2 ?_, h2 l₁ hl⟩
  have e : (fun v => l₁ (R.σ t⁻¹ (R.σ t v))) = l₁ := by
    funext v
    have h3 := hU.1.2 _ (PI.HwUniqW.inv_mem_UH ht) _ ht
    rw [show t⁻¹ * t = 1 from PI.HwUniqW.inv_mul_UH' ht, hU.1.1] at h3
    exact congrArg l₁ (congrArg (fun T : R.H →L[ℂ] R.H => T v) h3).symm
  show IsBes R z π (fun v => l₁ (R.σ t⁻¹ (R.σ t v)))
  rw [e]
  exact hl.1
