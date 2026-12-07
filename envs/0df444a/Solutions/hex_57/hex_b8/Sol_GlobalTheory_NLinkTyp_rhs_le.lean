-- Prove2me | solution 1 for GlobalTheory.NLinkTyp.rhs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:09.257001+00:00
-- url     : https://prove2.me/submissions/b59f0abf-7720-4b31-ba46-dbd7bc741f66

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParamsStatement
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_d6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_SemisimpleDecompositionOf
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_41.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarBoundOfMultiplicity
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_NLinkTyp_typePrime_size_terms_le_elementary
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_33.hex_2c.Thm_Formalism_MainNotions_LargeLevelLemmas_vdel_le
import Theorems.hex_96.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_f_eq
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_f8.hex_e4.Thm_Formalism_MainNotions_TwistedPlaces_t_ge
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
import Theorems.hex_a9.hex_2d.Thm_GlobalTheory_BCGal_AwayRep_congr
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_c5.Thm_UpperTheory_Small_localLevel_eq_one_of_not_mem_smallPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLinkTyp
namespace GlobalTheory.NLinkTyp
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (constantSecondHub C1 : ℝ) (hC68 : 0 ≤ constantSecondHub)
    (hC1 : 1 ≤ C1) (hpar : TwistedPlaces.ParametersPolynomiallyBounded L C1 P) (heta : (X.eta : ℝ) ≤ L.etaSz) (hK : KillingConditions.KillAt X.ρ)
    (i : D.nd.Loc) (hi : TwistedPlaces.TwLoc D i) (hl2 : D.nd.l i ∉ D.host.small) (hν : TwistedPlaces.nuL D (D.nd.l i) = 0) (π : D.nd.X i) (hπ : π ∈ D.nd.Zgood i) :
    PairedCharacterCondition.rhs constantSecondHub X.eta i (X.ρ i) π ≤
      (2000 * (constantSecondHub + 1) + 5 * C1) * L.sc.x ^ (2000 * (constantSecondHub + 1) + 5 * C1) * L.etaSz + TwistedPlaces.epsL (D.nd.l i) +
        TwistedPlaces.VVr D (D.nd.l i) + TwistedPlaces.vhE D (D.nd.l i) + TwistedPlaces.epsL (D.nd.l i) := by
  have hK1 := ((hK i hi).1 π hπ).2
  rw [hν, zero_add] at hK1
  have hK2 := (hK i hi).2
  have hVV : TwistedPlaces.VVr D (D.nd.l i) = ∑ e ∈ Finset.Ioo 0 D.R.t, (D.what₂.shaLen (D.nd.l i) e : ℝ) := by
    have : TwistedPlaces.VVr D (D.nd.l i) = ((∑ e ∈ Finset.Ioo 0 D.R.t, D.what₂.shaLen (D.nd.l i) e : ℚ) : ℝ) := by
      show ((∑ e ∈ Finset.Ico 1 D.R.t, D.what₂.shaLen (D.nd.l i) e : ℚ) : ℝ) = _
      congr 2
    rw [this]
    push_cast
    rfl
  have hvh : TwistedPlaces.vhE D (D.nd.l i) = (padicValNat (D.nd.l i) (hE D.host) : ℝ) := rfl
  have hZ : (∑ q ∈ D.nd.Q i, (PairedCharacterCondition.vZeta i q : ℝ)) = ((∑ v ∈ D.nd.Q i,
      lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1}) : ℚ) : ℝ) := by
    push_cast
    rfl

  have htr := TwistedPlaces.t_ge D
  have hnV : (D.R.nV : ℝ) = D.R.r + D.R.t := by unfold Ranks.nV; push_cast; ring
  have hv0 : (0 : ℝ) ≤ (D.nd.vdel i : ℝ) := by
    have : (0 : ℚ) ≤ D.nd.vdel i := by unfold NData.vdel; positivity
    exact_mod_cast this
  have hv : (D.nd.vdel i : ℝ) ≤ 2 * D.R.t := by
    have h1 := LargeLevelLemmas.vdel_le (D := D) i
    rw [UpperTheory.Small.localLevel_eq_one_of_not_mem_smallPrimes D.nd i hl2] at h1
    have h2 : (padicValNat (D.nd.l i) D.R.t.factorial : ℚ) ≤ D.R.t := by
      exact_mod_cast padicValNat_factorial_le (D.nd.l i) D.R.t
    have h3 : D.nd.vdel i ≤ 2 * (D.R.t : ℚ) := by push_cast at h1; linarith
    exact_mod_cast h3
  have hS := typePrime_size_terms_le_elementary (D.R.n : ℝ) D.R.t D.R.r D.R.nV D.R.f L.etaSz (X.eta : ℝ) (D.nd.vdel i : ℝ) constantSecondHub C1 L.sc.x
    (TwistedPlaces.f_eq D) (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) heta
    (TwistedPlaces.t_ge_one D) (TwistedPlaces.t_le_eta L P) (TwistedPlaces.n_ge_one D) hpar.2.2.2.1 hpar.2.2.2.2.1 hv0 hv hC68 hC1
    L.sc.one_lt_alt.le
  unfold PairedCharacterCondition.rhs PairedCharacterCondition.eT
  rw [hVV, hvh, hZ]
  linarith
end GlobalTheory.NLinkTyp
