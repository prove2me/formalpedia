-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_three_second_of_Q4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:02.048434+00:00
-- url     : https://prove2.me/submissions/24689bbb-5cc9-4031-9d6b-cc4675534af9

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_ca.hex_38.Thm_Formalism_MainNotions_ShortIntervalPrimes_Bmod_ge
import Theorems.hex_0e.hex_e7.Thm_Formalism_MainNotions_ShortIntervalPrimes_rhoErr_eq
import Theorems.hex_f7.hex_e6.Thm_Formalism_MainNotions_ShortIntervalPrimes_Emain_eq
import Theorems.hex_f0.hex_4e.Thm_Formalism_MainNotions_ShortIntervalPrimes_finite_norm_le
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_c5.Thm_Formalism_HermitianLattices_GL2PrimeSums_shortIntervalLowerBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (C0 Cr cr cQ : ℝ) (hC0 : 0 < C0) (hCr : 0 < Cr) (hcr : 0 < cr) (hcQ : 0 < cQ) :
    ∃ C0' c : ℝ, C0 ≤ C0' ∧ 0 < c ∧ ∀ (K0 : Type) [Field K0] [NumberField K0]
      (Comparison₂ : Ideal (NumberField.RingOfIntegers K0) → ℝ → (Ideal (NumberField.RingOfIntegers K0) → ℤ) → Prop),
      SiegelZeroExceptionalCharacter K0 Comparison₂ C0 Cr cr cQ → GrBound K0 → Deg2Bound K0 →
      ∀ qq : Ideal (NumberField.RingOfIntegers K0), qq ≠ ⊥ → ∀ X : ℝ, Bmod K0 qq ^ C0' ≤ X →
      ∀ I0, CoprimeTo K0 qq I0 → ∀ h : ℝ, rhoErr Cr cr (Bmod K0 qq) X ≤ h / 100 → h ≤ 1 →
        Bmod K0 qq ^ (7 : ℝ) ≤ h * X ^ ((1 : ℝ) / 3) →
        c * h * Bmod K0 qq ^ (-6 : ℝ) * X / Real.log X ≤ (nDeg1 K0 qq I0 X h : ℝ) := by
  obtain ⟨C0', c, h0, hc, core⟩ := Formalism.HermitianLattices.GL2PrimeSums.shortIntervalLowerBound C0 Cr cr cQ hC0 hCr hcr hcQ
  refine ⟨C0', c, h0, hc, ?_⟩
  intro K0 _ _ Comparison₂ hQ hG hD qq hqq X hX I0 hI0 h hρ hh1 hB7
  obtain ⟨be, th, halt, -, hpi⟩ := hQ qq hqq
  have hB := Bmod_ge hqq
  obtain ⟨hG1, hGB⟩ := hG qq hqq
  set B := Bmod K0 qq with hBdef
  have hB0 : 0 < B := by linarith
  set S1 : ℝ → Set (Ideal (NumberField.RingOfIntegers K0)) := fun Y =>
    {P | P.IsPrime ∧ CoprimeTo K0 qq P ∧ RayRel K0 qq P I0 ∧ (Ideal.absNorm P).Prime ∧
      (Ideal.absNorm P : ℝ) ≤ Y} with hS1
  set S2 : ℝ → Set (Ideal (NumberField.RingOfIntegers K0)) := fun Y =>
    {P | P.IsPrime ∧ CoprimeTo K0 qq P ∧ RayRel K0 qq P I0 ∧ ¬ (Ideal.absNorm P).Prime ∧
      (Ideal.absNorm P : ℝ) ≤ Y} with hS2
  have f1 : ∀ Y, (S1 Y).Finite := fun Y => (finite_norm_le Y).subset (fun P hP => hP.2.2.2.2)
  have f2 : ∀ Y, (S2 Y).Finite := fun Y => (finite_norm_le Y).subset (fun P hP => hP.2.2.2.2)
  have hsum : ∀ Y, piCC K0 qq I0 Y = (S1 Y).ncard + (S2 Y).ncard := by
    intro Y
    rw [← Set.ncard_union_eq ?_ (f1 Y) (f2 Y)]
    · unfold piCC
      congr 1
      ext P
      simp only [hS1, hS2, Set.mem_ofPred_eq, Set.mem_union]
      by_cases hp : (Ideal.absNorm P).Prime <;> simp [hp]
    · rw [Set.disjoint_left]
      intro P h1 h2
      exact h2.2.2.2.1 h1.2.2.2.1
  have hθ : th I0 ∈ ({-1, 0, 1} : Set ℤ) := by
    rcases halt with h | h
    · simp [h I0]
    · rcases h.1.1 I0 hI0 with h | h <;> simp [h]
  have hβ : th I0 ≠ 0 → 1 / 2 ≤ be ∧ be < 1 ∧ cQ / (B ^ 2 * Real.log B) ≤ 1 - be := by
    intro hne
    rcases halt with h | h
    · exact absurd (h I0) hne
    · exact h.2
  have hGpos : (0 : ℝ) < grCard K0 qq := by exact_mod_cast hG1
  have hQ' : ∀ Y : ℝ, B ^ C0 ≤ Y →
      |(grCard K0 qq : ℝ) * (((S1 Y).ncard : ℝ) + (S2 Y).ncard) - Formalism.HermitianLattices.GL2PrimeSums.Emain (th I0) be Y| ≤
        Formalism.HermitianLattices.GL2PrimeSums.rhoErr Cr cr B Y * Formalism.HermitianLattices.GL2PrimeSums.Emain (th I0) be Y := by
    intro Y hY
    have := hpi I0 hI0 Y hY
    rw [hsum Y, rhoErr_eq, ← Emain_eq] at this
    push_cast at this
    have e : (grCard K0 qq : ℝ) * (((S1 Y).ncard : ℝ) + (S2 Y).ncard) - Formalism.HermitianLattices.GL2PrimeSums.Emain (th I0) be Y =
        (grCard K0 qq : ℝ) * ((((S1 Y).ncard : ℝ) + (S2 Y).ncard) -
          Formalism.HermitianLattices.GL2PrimeSums.Emain (th I0) be Y / (grCard K0 qq : ℝ)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hGpos]
    calc (grCard K0 qq : ℝ) * |(((S1 Y).ncard : ℝ) + (S2 Y).ncard) -
          Formalism.HermitianLattices.GL2PrimeSums.Emain (th I0) be Y / (grCard K0 qq : ℝ)|
        ≤ (grCard K0 qq : ℝ) * (Formalism.HermitianLattices.GL2PrimeSums.rhoErr Cr cr B Y *
            (Formalism.HermitianLattices.GL2PrimeSums.Emain (th I0) be Y / (grCard K0 qq : ℝ))) :=
          mul_le_mul_of_nonneg_left this hGpos.le
      _ = _ := by field_simp
  have key := (core B (grCard K0 qq) be (th I0) (fun Y => (S1 Y).ncard) (fun Y => (S2 Y).ncard) hB
    (by exact_mod_cast hG1) hGB hθ hβ (fun Y hY => hD qq I0 Y hY) hQ' X hX).2 h hh1
    (by rw [← rhoErr_eq]; exact hρ) hB7
  refine key.trans (le_of_eq ?_)
  have hρ0 : 0 < rhoErr Cr cr B X := by unfold rhoErr; positivity
  have hh0 : 0 < h := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hX
  have hsub : S1 X ⊆ S1 (X * (1 + h)) := by
    intro P hP
    refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.trans ?_⟩
    nlinarith
  have hdiff : nDeg1 K0 qq I0 X h = (S1 (X * (1 + h)) \ S1 X).ncard := by
    unfold nDeg1
    congr 1
    ext P
    simp only [hS1, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨a, b, c', d, e, f⟩
      exact ⟨⟨a, b, c', d, f⟩, fun hh => absurd hh.2.2.2.2 (not_le.2 e)⟩
    · rintro ⟨⟨a, b, c', d, f⟩, hn⟩
      refine ⟨a, b, c', d, ?_, f⟩
      by_contra hle
      exact hn ⟨a, b, c', d, not_lt.1 hle⟩
  rw [hdiff, Set.ncard_sdiff hsub (f1 X), Nat.cast_sub (Set.ncard_le_ncard hsub (f1 _))]
end Formalism.MainNotions.ShortIntervalPrimes
