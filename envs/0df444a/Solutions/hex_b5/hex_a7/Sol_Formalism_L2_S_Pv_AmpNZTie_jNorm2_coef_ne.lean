-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpNZTie.jNorm2_coef_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:24:47.005929+00:00
-- url     : https://prove2.me/submissions/38cfdb00-3ad7-4aea-8fc5-38eade6ac9dc

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Theorems.hex_24.hex_d0.Thm_Formalism_L2_S_Pv_AmpNZTie_stdL_c
import Theorems.hex_f7.hex_5f.Thm_Formalism_L2_S_Pv_AmpNZTie_jNorm2_std
import Theorems.hex_49.hex_f4.Thm_Formalism_L2_S_Pv_AmpNZTie_normSq_tie
import Theorems.hex_42.hex_6d.Thm_Formalism_L2_S_Pv_AmpNZTie_stdF_coef
import Theorems.hex_9c.hex_25.Thm_Formalism_L2_S_Pv_AmpNZTie_be_turn
import Theorems.hex_94.hex_96.Thm_Formalism_L2_S_Pv_AmpNZTie_be_dil
import Theorems.hex_d6.hex_10.Thm_P2M_Formalism_L2_S_Pv_AmpNZTie_be_turn__bed6348e1b61
import Theorems.hex_61.hex_92.Thm_P2M_Formalism_L2_S_Pv_AmpNZTie_be_dil__49f06d354f64
import Theorems.hex_d9.hex_7d.Thm_Formalism_L2_S_Pv_AmpNZTie_normSq_ne_of_beta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_89.hex_1c.Thm_Formalism_FourierDecayAlt_P_b_any_of_xi
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_66.hex_9e.Thm_Formalism_L2_S_Pv_PeriodG_exponent_ok
import Theorems.hex_1c.hex_ba.Thm_Formalism_MainNotions_BigCellDensity_settingTie
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_64.hex_af.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dMi_mem_UH
import Theorems.hex_47.hex_42.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_deltaN_pos
import Theorems.hex_9b.hex_49.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isSection_tr
import Theorems.hex_ff.hex_99.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_unitary_rep
import Theorems.hex_bd.hex_e9.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_translate
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}
namespace Formalism.L2.S.Pv.AmpNZTie
theorem _root_.solution {k0 r : ℕ} (hk2 : 2 ≤ k0 + 1) (L : LocBessel (k0 + 1) r)
    (ka : ℝ) (hka : 0 < ka) (hc : L.c = ((2 * ka : ℝ) : ℂ)) (hκ0 : L.κN ≠ 0) (hκT : L.κN ≠ ⊤)
    (μsec : ℂ → Matrix (Fin (k0 + 1 + 1)) (Fin (k0 + 1 + 1)) ℂ) (hsec : IsSection (k0 + 1) r L.z L.z' μsec)
    (h : ℝ) (hgap : GapAtLeast L.ε L.lam h) (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK (k0 + 1) r h)
    (v v' : L.Hs) (hv : v ∈ PI.UpqRep.smoothVecs (k := k0 + 1) (r := r) (turnL L ka).σ)
    (hv' : v' ∈ PI.UpqRep.smoothVecs (k := k0 + 1) (r := r) (turnL L ka).σ)
    (l : L.Wp) (l' : L.Wq) (ξ : L.Wp) (ξ' : L.Wq)
    (hbe : Formalism.FourierDecayAlt.ThreeDimData.be L.z L.c L.π L.σ L.μW L.μN v v = (innerSL ℂ l).smulRight l)
    (hbe' : Formalism.FourierDecayAlt.ThreeDimData.be L.z' L.c L.π' L.σ L.μW' L.μN v' v' = (innerSL ℂ l').smulRight l')
    (hl : ⟪l, ξ⟫_ℂ ≠ 0) (hl' : ⟪ξ', l'⟫_ℂ ≠ 0)
    (hCI : Formalism.MainNotions.S.Pv.BetaCut.CoefInCC) (hBI : Formalism.MainNotions.S.Pv.BetaCut.BetaInfCoefNZ) :
    jNorm2 L (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') μsec ≠ 0 := by
  intro h0
  have hκ : 0 < ka⁻¹ := inv_pos.2 hka
  have hstd := jNorm2_std L ka hka hc hk2 (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ') μsec hsec
  rw [h0, mul_zero] at hstd
  have hsec₁ : IsSection (k0 + 1) r (stdL L ka hka).z (stdL L ka hka).z' (secTr 1 μsec) := isSection_tr one_pos hsec
  have hκ0₁ : (stdL L ka hka).κN ≠ 0 :=
    mul_ne_zero hκ0 (ENNReal.ofReal_pos.2 (deltaN_pos hκ one_pos)).ne'
  have hκT₁ : (stdL L ka hka).κN ≠ ⊤ := ENNReal.mul_ne_top hκT ENNReal.ofReal_ne_top
  obtain ⟨D, hDz, hDz', hDπ, hDπ', hDμW, hDμN, hDμW', hDsec⟩ :=
    Formalism.MainNotions.BigCellDensity.settingTie k0 r (stdL L ka hka) (secTr 1 μsec) (stdL_c L ka hka) hsec₁ hκ0₁ hκT₁
  have hσt := turn_hσ L
  obtain ⟨-, hmulT, -⟩ := Formalism.MainNotions.LeviCoordinates.discrete_series_unitary_rep hσt
  have hdMi := dMi_mem_UH (k := k0 + 1) (r := r) hκ one_pos
  have hvt : (turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v ∈ PI.UpqRep.smoothVecs (k := k0 + 1) (r := r) (turnL L ka).σ :=
    Formalism.MainNotions.LeviCoordinates.smooth_vectors_translate (turnL L ka).σ hmulT hdMi hv
  have hvt' : (turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v' ∈ PI.UpqRep.smoothVecs (k := k0 + 1) (r := r) (turnL L ka).σ :=
    Formalism.MainNotions.LeviCoordinates.smooth_vectors_translate (turnL L ka).σ hmulT hdMi hv'
  set Fc := Formalism.MainNotions.S.Pv.BetaCut.coefM (turnL L ka).σ ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v)
    ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v') ξ ξ' with hFc
  have hN : Formalism.FourierDecayAlt.B.normSq D Fc = 0 := by
    rw [normSq_tie hk2 (stdL L ka hka) (stdL_c L ka hka) (secTr 1 μsec) hsec₁ D
      ⟨hDz, hDz', hDπ, hDπ', hDμW, hDμN, hDμW', hDsec⟩ Fc (stdF L ka (Formalism.MainNotions.S.Pv.AmpDD.coefF L v v' ξ ξ'))
      (fun x hx => (stdF_coef L ka hka v v' ξ ξ' x hx).symm)]
    exact hstd

  obtain ⟨m, hmA, hmh⟩ := Formalism.L2.S.Pv.PeriodG.exponent_ok (k0 + 1) r hok L.ε
  have hAm : Formalism.FourierDecayAlt.B.AB (k0 + 1) r ≤ m := by
    have hle : Formalism.FourierDecayAlt.B.AB (k0 + 1) r ≤ Formalism.FourierDecayAlt.ThreeDimData.AG (k0 + 1) r := by
      unfold Formalism.FourierDecayAlt.B.AB Formalism.FourierDecayAlt.ThreeDimData.AG
      have h1 : (1 : ℝ) ≤ ((k0 + 1 : ℕ) : ℝ) + r := by push_cast; linarith [(Nat.cast_nonneg k0 : (0:ℝ) ≤ k0), (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      have h2 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      nlinarith
    linarith
  obtain ⟨c, hc0, -, -, hβ, -, -⟩ := Formalism.FourierDecayAlt.P.b_any_of_xi (k0 + 1) r _ _ D (Formalism.FourierDecayAlt.B.AB (k0 + 1) r) le_rfl
  have hF5 : Formalism.FourierDecayAlt.B.InCC (Formalism.FourierDecayAlt.B.AB (k0 + 1) r) 5 Fc :=
    hCI (k0 + 1) r L.ε L.lam L.Hs (turnL L ka).σ h m _ L.hlam hσt hgap hmh hAm _ hvt _ hvt' L.Wp L.Wq ξ ξ'
  have : SigmaFinite L.μN := (Formalism.MainNotions.BridgeCSB.haarLieN _ _ _ hκ0 hκT).1
  have hbD : Formalism.FourierDecayAlt.ThreeDimData.be D.z cStd D.π (turnL L ka).σ D.μW D.μN ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v)
      ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v) = (innerSL ℂ ((fun _ => l) ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v))).smulRight
        ((fun _ => l) ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v)) := by
    rw [hDz, hDπ, hDμW, hDμN, be_dil L ka hka v v, be_turn L ka hc v v]
    exact hbe
  have hbD' : Formalism.FourierDecayAlt.ThreeDimData.be D.z' cStd D.π' (turnL L ka).σ D.μW' D.μN ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v')
      ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v') = (innerSL ℂ ((fun _ => l') ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v'))).smulRight
        ((fun _ => l') ((turnL L ka).σ (dMi (k0 + 1) r ka⁻¹ 1) v')) := by
    rw [hDz', hDπ', hDμW', hDμN, be_dil' L ka hka v' v', be_turn' L ka hc v' v']
    exact hbe'
  have hbI := hBI (k0 + 1) r _ _ D L.ε L.lam L.Hs (turnL L ka).σ h L.hlam hσt hgap hok _ _ (fun _ => l) (fun _ => l')
    ξ ξ' hvt hvt' hbD hbD' hl hl'
  have hbeta : Formalism.FourierDecayAlt.B.beta D Fc Fc ≠ 0 := by
    rw [hβ Fc Fc hF5 hF5]
    exact mul_ne_zero (by exact_mod_cast hc0.ne') hbI
  exact normSq_ne_of_beta D Fc hbeta hN
end Formalism.L2.S.Pv.AmpNZTie
