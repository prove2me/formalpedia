-- Prove2me | solution 1 for GlobalTheory.TwoSidedMomentsGap.two_sided_moments_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:02:53.942093+00:00
-- url     : https://prove2.me/submissions/6ef49c3c-d738-4258-b77a-59cdfb5c4dc8

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MomAllP
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_74.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AbsOfRange
import Definitions.hex_1e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTranslate
import Definitions.hex_1a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvMomentOfBessel
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_b0.hex_4a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupBesselGrowthStatement
import Definitions.hex_f2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamiliesHaveLargeGapOfNumericalHypotheses
import Definitions.hex_80.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedBesselMapsAnyScalePieriConstants
import Definitions.hex_0d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapsProportionalDiscreteSeriesLargeGap
import Definitions.hex_fa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeLocalDataMomentPieriHypothesesStatement
import Definitions.hex_61.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneMajorantLengthMomentLowestKTypeStatement
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKFiniteBesselPeriodNeZeroGapStatement
import Definitions.hex_51.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InverseMajorantLengthMomentLargeGapStatement
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantLengthTwoSidedMomentsLargeGap
import Theorems.hex_db.hex_53.Thm_BranchingSupport_TensInh_lenA_eq_lA
import Theorems.hex_6f.hex_d7.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_ae_UH_of_quot
import Theorems.hex_ec.hex_16.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_muSof_facts
import Theorems.hex_80.hex_62.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_cayley_maps
import Theorems.hex_2e.hex_86.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uh_inv
import Theorems.hex_54.hex_b4.Thm_GlobalTheory_Amp_RangeModel_sizes_of
import Theorems.hex_48.hex_56.Thm_GlobalTheory_AmpMoments_haar_of_conj
import Theorems.hex_38.hex_1f.Thm_GlobalTheory_AmpMoments_isBesselMapSm_of
import Theorems.hex_b6.hex_a9.Thm_GlobalTheory_AmpMoments_lenA_mul
import Theorems.hex_1f.hex_c6.Thm_GlobalTheory_AmpMoments_lintegral_translate
import Theorems.hex_c8.hex_09.Thm_GlobalTheory_AmpMoments_size_bound
import Theorems.hex_59.hex_2f.Thm_GlobalTheory_BesselMoveGap_bessel_move_gap
import Theorems.hex_75.hex_a6.Thm_GlobalTheory_T_amplitudeLocalData_momentPieriHypotheses
import Theorems.hex_1b.hex_93.Thm_GlobalTheory_T_exists_unitaryTorus_scale_besselCharacter
import Theorems.hex_35.hex_32.Thm_GlobalTheory_T_momentPieriNumerics_of_sizeHyps
import Theorems.hex_fa.hex_f5.Thm_GlobalTheory_TwoSidedMoments_hypTT_self
import Theorems.hex_9d.hex_9b.Thm_GlobalTheory_TwoSidedMoments_rd_le_b
import Theorems.hex_bf.hex_37.Thm_GlobalTheory_TwoSidedMoments_rpow_bridge
import Theorems.hex_e0.hex_5a.Thm_GlobalTheory_TwoSidedMoments_size_bound_inv
import Theorems.hex_99.hex_62.Thm_GlobalTheory_TwoSidedMomentsGap_family_through_gap
import Theorems.hex_e0.hex_42.Thm_GlobalTheory_TwoSidedMomentsGap_inv_moment_of_bessel_gap
import Theorems.hex_a6.hex_ef.Thm_GlobalTheory_TwoSidedMomentsGap_moment_of_bessel_gap
import Theorems.hex_81.hex_aa.Thm_GlobalTheory_isDS_of_isDG
import Theorems.hex_30.hex_65.Thm_GlobalTheory_rep_basic_of_isDS
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.TensCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SmoothDecompositionForms (HRep IsSmoothMap IsSmoothMapInto IsSmoothMapFrom IsSmoothDecomp IsSignedDecomp IsFormRep
  tensSmooth tensAct tensForm pureT contr LieWord Mx Ix)
variable {k r : ℕ}
end GlobalTheory.TensCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp GlobalTheory.TypeAsm Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.TwoSidedMomentsGap
open GlobalTheory.AmpMoments GlobalTheory.TwoSidedMoments
theorem solution : GlobalTheory.GapIn.Hyp → ∀ Cg cb Cu cT CT C0 : ℝ, ∃ CH : ℝ, 0 ≤ CH ∧
    ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl : ℝ), 1000 ≤ Cl → HypZ D large₂ C' Cl Cg cb Cu cT CT C0 →
    ∀ τ w (W : LocW D.R.k D.R.rS), GoodW D τ w w 1 W → ∀ A : LocS W, GoodS D (lamD D τ) A →
    ∀ q : ℕ, q ≤ D.R.k * D.R.m ^ 3 → MomBd W.z W.νS A.Φ q (large₂.sc.b ^ (CH * (D.R.m : ℝ))) ∧
      ∀ a : Fin (D.R.rS + 1), ∫⁻ x, ENNReal.ofReal ((lA D.R.k D.R.rS W.z (Matrix.of x) a)⁻¹ ^ (2 * q)) *
        (‖A.Φ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂W.νS ≤
        ENNReal.ofReal ((large₂.sc.b ^ (CH * (D.R.m : ℝ))) ^ (2 * q)) * l2SG W.νS A.Φ := by
  intro hH Cg cb Cu cT CT C0
  refine ⟨2 * |Cg| + 2 + |CT| + 10 * max 2 Cu, by positivity, ?_⟩
  intro D large₂ C' Cl hCl hZ τ w W hW A hA q hq
  haveI := FiniteDimensional.complete ℂ W.Wp
  obtain ⟨-, -, hb, hm, -, -, -, hmk, hv, -, hka, hvb, hg, hgb, hCg, -, hT, -⟩ :=
    GlobalTheory.Amp.RangeModel.sizes_of D large₂ C' Cl Cg cb Cu cT CT C0 (rd_le_b D large₂ C' Cl Cg cb Cu cT CT C0 hCl hZ) hZ
  have hTT := hypTT_self D large₂ C' Cl Cg cb Cu cT CT C0 hZ w
  have hb1 : 1 ≤ large₂.sc.b := by have := Real.add_one_le_exp 1; linarith
  have hb0 : 0 ≤ large₂.sc.b := by linarith
  obtain ⟨hNum, -, heps⟩ := GlobalTheory.T.momentPieriNumerics_of_sizeHyps D large₂ C' Cl Cg cb Cu cT CT C0 hZ hCl τ w (uOne D w τ) (fun i => by
    have := i.isLt
    simp only [uOne]
    rw [dif_pos ⟨by omega, by omega⟩]; rfl)
  set ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ := 0 with hν0
  have e0 : (fun i => lamD D τ i + (ν i : ℝ)) = lamD D τ := funext fun i => by simp [hν0]
  have hn0 : n1 ν = 0 := by simp [hν0, n1]

  have hm1 : D.R.rS + 1 ≤ D.R.m := by omega
  have hkm : D.R.k * D.R.m ^ 4 ≤ D.R.k * D.R.k := Nat.mul_le_mul_left _ hmk
  have hq1 : (D.R.rS + 1) * q ≤ D.R.k * D.R.m ^ 4 :=
    calc (D.R.rS + 1) * q ≤ D.R.m * (D.R.k * D.R.m ^ 3) := Nat.mul_le_mul hm1 hq
      _ = D.R.k * D.R.m ^ 4 := by ring
  have hr1 : n1 ν + (D.R.rS + 1) * q ≤ D.R.k * D.R.m ^ 5 := by
    rw [hn0, zero_add]
    exact hq1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num)))
  have hr2 : (D.R.rS + 1) * q ≤ 2 * (2 * D.R.rS + D.R.k + 1) ^ 2 := by
    refine hq1.trans (hkm.trans ?_)
    nlinarith
  have hr3 : D.R.rS * q ≤ 2 * (2 * D.R.rS + D.R.k + 1) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hr2
  let R0 : Rep D.R.k D.R.rS := { H := A.H, σ := A.σ }
  obtain ⟨hA1, hA2, hA3, -, hA5, hA6, hA7, hA8, hA9, -⟩ := hA
  rw [← heps] at hA2 hA7
  have hDS : R0.IsDS (PI.BesselPeriodGGP.eps48 D.R.k D.R.rS) (fun i => lamD D τ i + (ν i : ℝ)) := by
    rw [e0]; exact ⟨hA1, hA2⟩
  have hA7' : ∃ P, PI.UpqRep.IsCayleyU D.R.k D.R.rS (PI.BesselPeriodGGP.eps48 D.R.k D.R.rS) P ∧
      A.v0 ∈ PI.UpqRep.lowKSub (PI.BesselPeriodGGP.eps48 D.R.k D.R.rS) (fun a => lamD D τ a + (ν a : ℝ))
        (fun g => R0.σ (P⁻¹ * g * P)) := by
    rw [e0]; exact hA7
  obtain ⟨R, hFamG, hR⟩ := family_through_gap hH _ _ _ _ _ _ _ _ _ ν R0 hNum hDS (by rw [hn0]; exact Nat.zero_le _)
  have hFam : IsFam (lamD D τ) (D.R.k * D.R.m ^ 5) R := fun ν' hν' => GlobalTheory.isDS_of_isDG (hFamG ν' hν')

  set c : ℝ := 2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) with hc
  have hc2 : c = 2 * (Real.pi / D.host.v / gg D) := by rw [hc, hka, gg]; ring
  have hc0 : 0 < c := by rw [hc2]; have := Real.pi_pos; positivity
  obtain ⟨t, htG, htN, htz, hts⟩ := GlobalTheory.T.exists_unitaryTorus_scale_besselCharacter D.R.k D.R.rS (c : ℂ) (by exact_mod_cast hc0.ne')
  choose s hs0 hs1 hs2 hs3 using hts
  have htd : IsUnit t.det := Matrix.isUnit_det_of_right_inverse (Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.uh_inv htG).2.1
  obtain ⟨U, U', l, l', dg, hS, -⟩ := GlobalTheory.T.amplitudeLocalData_momentPieriHypotheses hH D large₂ C' Cl Cg cb Cu cT CT C0 hZ hCl τ w w 1 W hTT one_pos hW t htG
    htN (fun z hz => (htz z hz).2) R hFam
  obtain ⟨-, -, hz, -, hTz, -, hG, -, -, -, -, -, hQ, -⟩ := hW
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hS.2.2.1
  have hSide : SideG D.R.k D.R.rS W.z W.π U W.μW W.μN W.μG W.νS :=
    ⟨g1, g2, g3, g4, g5, haar_of_conj htd htN g6, g7, hQ⟩
  have hB := (((GlobalTheory.BesselMoveGap.bessel_move_gap hH _ _ W.Wp W.z W.π U (c : ℂ) W.μW W.μN W.μG W.νS t htG htN
    (htz _ hz).2.1 (htz _ hz).2.2 hSide).2 R0 (GlobalTheory.TensCompare.isURepOn_of_isDS hDS)).1 A.B).1 (isBesselMapSm_of hA3)
  obtain ⟨hmul, -⟩ := GlobalTheory.rep_basic_of_isDS hH.1.1.2.2.1 _ _ _ _ R0 hDS
  obtain ⟨m0, m1⟩ := Formalism.FourierDecayAlt.P.DDSmoothness.muSof_facts g5 g6
  have hae := Formalism.FourierDecayAlt.P.DDSmoothness.ae_UH_of_quot g7.2.2.1 m0 m1 g8
  set νq := W.νS.map fun x => fun i j => (t⁻¹ * Matrix.of x) i j with hνq
  have hpt : ∀ᵐ x ∂νq, A.Φ (t * Matrix.of x) = A.B (R0.σ t (R0.σ (Matrix.of x) A.v0)) := by
    filter_upwards [hae] with x hx
    exact congrArg A.B (hmul t htG _ hx A.v0)
  have e1 : l2SG W.νS A.Φ = l2SG νq (fun g => A.B (R0.σ t (R0.σ g A.v0))) := by
    unfold l2SG
    rw [lintegral_translate W.νS t htd]
    refine lintegral_congr_ae ?_
    filter_upwards [hpt] with x hx
    rw [← hx]; rfl
  have hfr : 0 < Module.finrank ℂ W.Wp := by
    obtain ⟨_, _, -, hρ⟩ := g3
    haveI := hρ.1
    exact Module.finrank_pos
  have hne0 : l2SG νq (fun g => A.B (R0.σ t (R0.σ g A.v0))) ≠ 0 := by
    rw [← e1, hA9]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hneT : l2SG νq (fun g => A.B (R0.σ t (R0.σ g A.v0))) ≠ ⊤ := by
    rw [← e1, hA9]; exact ENNReal.ofReal_ne_top
  have hTz1 : 1 ≤ Tz D.R.k D.R.rS W.z := by
    rw [hTz]; unfold Tr; exact_mod_cast (le_trans (by norm_num) hTT.2.2.1)
  have hCH : (2 * Cg + 2 + |CT| + 10 * max 2 Cu) * (D.R.m : ℝ) ≤ (2 * |Cg| + 2 + |CT| + 10 * max 2 Cu) * (D.R.m : ℝ) := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Cg)]
  have hpow : (large₂.sc.b ^ ((2 * Cg + 2 + |CT| + 10 * max 2 Cu) * (D.R.m : ℝ))) ^ (2 * q) ≤
      (large₂.sc.b ^ ((2 * |Cg| + 2 + |CT| + 10 * max 2 Cu) * (D.R.m : ℝ))) ^ (2 * q) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hb0 _) (Real.rpow_le_rpow_of_exponent_le hb1 hCH) _
  have hm' : (D.R.m : ℝ) = 2 * D.R.rS + 2 := by rw [hm]; push_cast; ring
  have hsa : ∀ a, ‖s a‖ ≤ max (Real.pi / D.host.v / gg D) (Real.pi / D.host.v / gg D)⁻¹ ^ D.R.rS ∧
      ‖s a‖⁻¹ ≤ max (Real.pi / D.host.v / gg D) (Real.pi / D.host.v / gg D)⁻¹ ^ D.R.rS := fun a => by
    have h1 := hs1 a
    have h2 := hs2 a
    rw [Complex.norm_real, Real.norm_of_nonneg hc0.le, ← inv_div c 2, hc2,
      mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at h1 h2
    exact ⟨h1, h2⟩
  constructor
  · intro a
    have key := moment_of_bessel_gap hH hS ν q hr1 hr2 R0 hR _ hB A.v0 hA6 hA7' hne0 hneT a
    have hsz := size_bound (q := q) (Cu := Cu) hb hv hvb hg hgb hCg (T := Tz D.R.k D.R.rS W.z) (CT := CT)
      (r := D.R.rS) (by rw [hTz]; have := hT w; rw [hm] at this; exact_mod_cast this) (norm_nonneg (s a)) (hsa a).1
    rw [rpow_bridge hb0, ← hm'] at hsz
    rw [e1]
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hsz.trans hpow)) _)
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right key _)
    rw [lintegral_translate W.νS t htd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hpt] with x hx
    rw [← hx, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← lenA_mul W.z t (Matrix.of x) s hs0 (fun b => hs3 b _ hz), BranchingSupport.TensInh.lenA_eq_lA]
    rfl
  · intro a
    have key := inv_moment_of_bessel_gap hH hS hTz1 ν q (by rw [hn0]; exact Nat.zero_le _) hr3 R0 hR _ hB A.v0 hA6
      hA7' hne0 hneT a
    have hsz := size_bound_inv (Cu := Cu) (CT := CT) hb hv hvb hg hgb hCg (r := D.R.rS)
      (inv_nonneg.2 (norm_nonneg (s a))) (hsa a).2
    rw [← hm'] at hsz
    have hsz2 : (‖s a‖⁻¹) ^ (2 * q) * ((large₂.sc.b ^ max 2 Cu) ^ (2 * D.R.rS)) ^ (2 * q) ≤
        (large₂.sc.b ^ ((2 * |Cg| + 2 + |CT| + 10 * max 2 Cu) * (D.R.m : ℝ))) ^ (2 * q) := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hsz _).trans hpow
    rw [e1]
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsz2) _)
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right key _)
    rw [lintegral_translate W.νS t htd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hpt] with x hx
    rw [← hx, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← mul_inv,
      ← lenA_mul W.z t (Matrix.of x) s hs0 (fun b => hs3 b _ hz), BranchingSupport.TensInh.lenA_eq_lA]
    rfl
