-- Prove2me | solution 1 for GlobalTheory.AmpTKGapOne.oneBesselTor_of_gapHyp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:59:27.509957+00:00
-- url     : https://prove2.me/submissions/3df5f08e-7980-4504-9d26-8681bacf97b1

import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_b9.hex_ce.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPtRepTrDat
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_29.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneBesselTorOfHyps
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselCellGapConstantStatement
import Definitions.hex_df.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellTrivialStabiliserAndMeasuresStatement
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairSpaceMajorantIntegrableBigCellStatement
import Definitions.hex_73.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallCellRelevantPointsHaarQuotientMajorantStatement
import Definitions.hex_86.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIdentityTranslatesKFiniteLargeGapStatement
import Definitions.hex_74.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBesselMapsLargeGapPeriodIdentitiesStatement
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFiniteCoefAndTorusTranslateIsBesselCoefLargeGapStatement
import Definitions.hex_c8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKFinCoefTorusNe
import Definitions.hex_85.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneBesselTorusTranslatesLargeGap
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_AmpTK_J_eq_orbInt
import Theorems.hex_e1.hex_84.Thm_GlobalTheory_AmpTK_isCoef_zero
import Theorems.hex_2e.hex_c1.Thm_GlobalTheory_AmpTK_kfin_zero
import Theorems.hex_40.hex_fc.Thm_GlobalTheory_GapAmpTK_exists_kFinCoef_torus_ne
import Theorems.hex_3b.hex_81.Thm_GlobalTheory_SnMass_Inhab_exists_isHaarOn
import Theorems.hex_7c.hex_dc.Thm_GlobalTheory_T_besselAmplitude_identity_translates_kFinite_largeGap
import Theorems.hex_00.hex_a8.Thm_GlobalTheory_T_bigCell_trivialStabiliser_and_measures
import Theorems.hex_83.hex_e9.Thm_GlobalTheory_T_exists_besselCell_gap_constant
import Theorems.hex_02.hex_b6.Thm_GlobalTheory_T_exists_besselMaps_largeGap_periodIdentities
import Theorems.hex_13.hex_6a.Thm_GlobalTheory_T_kFiniteCoef_and_torusTranslate_isBesselCoef_largeGap
import Theorems.hex_83.hex_d1.Thm_GlobalTheory_T_pair_space_majorant_integrable_big_cell
import Theorems.hex_c9.hex_92.Thm_GlobalTheory_T_smallCell_relevant_points_haar_quotient_majorant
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpTKGapOne
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S BranchingSupport GlobalTheory.CellAmp GlobalTheory.AmpTK
theorem solution : GlobalTheory.GapIn.Hyp → ∃ Cgf : ℝ, ∀ D : D7, Formalism.MainNotions.FrameBoundFromBesselTorus.OneBesselTor D Cgf := by
  intro H
  obtain ⟨Cgf, hCgf⟩ := GlobalTheory.T.exists_besselCell_gap_constant
  refine ⟨Cgf, fun D => ?_⟩
  intro L f κ₀ κ τ hκ₀ hκ hτ hc hκN hκNt hε hgap hf
  obtain ⟨h, hg, hok, hgc⟩ := hCgf D L.ε L.lam hgap
  have hc0 : L.c ≠ 0 := by
    rw [hc]; unfold cOfDpsi
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast hκ₀.ne')
  obtain ⟨μG, hμG⟩ := GlobalTheory.SnMass.Inhab.exists_isHaarOn D.R.k D.R.rS
  obtain ⟨l, l', hBe, hl, hl'⟩ := GlobalTheory.T.exists_besselMaps_largeGap_periodIdentities H _ _ L h hg hok hc0 hκN hκNt
  have hBig : ∀ (c : Fin D.R.rS → ℂ) (μ : Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ), (∀ a, c a ≠ 0) →
      μᴴ * Hb D.R.k * μ = Hb D.R.k → OneAt L l l' (bigCell D.R.k D.R.rS c μ) (pairMeas L) := by
    intro c μ hc' hμ
    obtain ⟨h1, h2, h3, h4, h5⟩ := GlobalTheory.T.bigCell_trivialStabiliser_and_measures _ _ L μG hok.1 hκNt hκN hc0 hμG c μ hc' hμ
    obtain ⟨b, hb0, hb, hint⟩ := GlobalTheory.T.pair_space_majorant_integrable_big_cell _ _ L h hok hgc hκNt hκN hc0 c μ hc' hμ
    exact GlobalTheory.T.besselAmplitude_identity_translates_kFinite_largeGap H _ _ L h μG l l' hg hok hc0 hμG hBe _ _ _ _ h1 h2 h3 h4 h5 b hb0 hb hint
  have hCell : ∀ (γ : Point ℂ (D.R.rS + 1)) (g : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ)
      (μR : Measure (Mt D.R.k D.R.rS)) (ν : Measure (PairSp D.R.k D.R.rS)),
      Formalism.MainNotions.S.ThB.Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0 → IsPtRep L γ g → IsRelStab L g →
      IsRootMeas L γ g μR → IsOrbQuot L g μR ν → OneAt L l l' g ν := by
    intro γ g μR ν h0 h1 h2 h3 h4
    obtain ⟨hR, ⟨νR, hQ⟩, b, hb0, hb, hint⟩ := GlobalTheory.T.smallCell_relevant_points_haar_quotient_majorant _ _ L h μG hok hgc hκNt hκN hc0 hμG γ g μR ν h0 h1 h2 h3 h4
    exact GlobalTheory.T.besselAmplitude_identity_translates_kFinite_largeGap H _ _ L h μG l l' hg hok hc0 hμG hBe g μR νR ν h1.1 h2 hR h4 hQ b hb0 hb hint
  obtain ⟨⟨s, hs⟩, -⟩ := GlobalTheory.T.kFiniteCoef_and_torusTranslate_isBesselCoef_largeGap H _ _ L l l' κ τ hκ hτ f hf
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨fun _ => 0, 1, one_ne_zero, ⟨0, 0, fun _ => by simpa using GlobalTheory.AmpTK.kfin_zero L.σ,
      fun _ => by simpa using GlobalTheory.AmpTK.kfin_zero L.σ, fun _ => by simp⟩, ?_, ?_⟩
    · intro c μ hc' hμ
      obtain ⟨A, hA⟩ := hBig c μ hc' hμ
      rw [J_eq_orbInt, J_eq_orbInt, hA _ 0 (GlobalTheory.AmpTK.isCoef_zero L l l'), hA f 0 hs]
      simp
    · intro γ g μR ν h0 h1 h2 h3 h4
      obtain ⟨A, hA⟩ := hCell γ g μR ν h0 h1 h2 h3 h4
      rw [hA _ 0 (GlobalTheory.AmpTK.isCoef_zero L l l'), hA f 0 hs]
      simp
  · have hs' := hs
    obtain ⟨m, x, y, X, hxy, -, hsdef⟩ := hs'
    have hx : ∃ x ∈ (rep L).TK, l x ≠ 0 := by
      by_contra hne
      push_neg at hne
      apply hs0
      rw [hsdef]
      exact Finset.sum_eq_zero fun i _ => by rw [hne _ (hxy i).1, inner_zero_left]
    have hy : ∃ y ∈ (rep L).TK, l' y ≠ 0 := by
      by_contra hne
      push_neg at hne
      apply hs0
      rw [hsdef]
      exact Finset.sum_eq_zero fun i _ => by rw [hne _ (hxy i).2, map_zero, inner_zero_right]
    obtain ⟨f₁, s₁, hf₁, hc₁, hs₁⟩ := GlobalTheory.GapAmpTK.exists_kFinCoef_torus_ne H _ _ L l l' κ τ hκ hτ hl hl' hx hy
    refine ⟨f₁, s₁ / s, div_ne_zero hs₁ hs0, hf₁, ?_, ?_⟩
    · intro c μ hc' hμ
      obtain ⟨A, hA⟩ := hBig c μ hc' hμ
      rw [J_eq_orbInt, J_eq_orbInt, hA _ _ hc₁, hA f s hs, smul_smul, div_mul_cancel₀ _ hs0]
    · intro γ g μR ν h0 h1 h2 h3 h4
      obtain ⟨A, hA⟩ := hCell γ g μR ν h0 h1 h2 h3 h4
      rw [hA _ _ hc₁, hA f s hs, smul_smul, div_mul_cancel₀ _ hs0]
