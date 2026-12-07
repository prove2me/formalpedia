-- Prove2me | solution 1 for GlobalTheory.SpecialSmall.qd_le_lStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:08:52.103882+00:00
-- url     : https://prove2.me/submissions/c102e8e0-dfad-45a0-b588-47e33323533a

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e9.hex_25.Thm_Formalism_IrreducibleCountingLemmas_Z_BN_Kills_mul_right
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_ef.hex_c9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseSizes_lStar_pos
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_06.hex_4b.Thm_GlobalTheory_SplitOffPlaces_sqrt_sq
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.SpecialSmall
open Filter Real
open Formalism.MainNotions.TwistedPlaces
namespace GlobalTheory.SpecialSmall
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) :
    (D.host.q : ℝ) ≤ TwistedPlaces.lStar L ∧ (D.host.d : ℝ) ≤ TwistedPlaces.lStar L ∧
      ∀ l ∈ D.host.small, (l : ℝ) ≤ TwistedPlaces.lStar L := by
  have hl1 : L.sc.b' + L.Sc + L.etaSz + L.sc.b / lStar L < lStar L := P.lstar1
  have hpos := lStar_pos L
  have hb' := b'_pos L; have := L.Sc_pos; have := L.etaSz_pos
  have hbl : L.sc.b ≤ lStar L ^ 2 := by
    have : L.sc.b / lStar L < lStar L := by linarith
    rw [div_lt_iff₀ hpos] at this; nlinarith
  have hsq : Real.sqrt L.sc.b ≤ lStar L := by
    have := Real.sqrt_le_sqrt hbl
    rwa [Real.sqrt_sq hpos.le] at this
  have hc := P.condE_le
  rw [← Real.sqrt_eq_rpow] at hc
  have hq1 : (1 : ℝ) ≤ D.host.q := by
    have := D.host.qd_big.1; exact_mod_cast (by omega : 1 ≤ D.host.q)
  have hd1 : (1 : ℝ) ≤ D.host.d := by
    have := D.host.qd_big.2; exact_mod_cast (by omega : 1 ≤ D.host.d)
  have hpos' : 0 < LevelStarExponents.condE D :=
    Nat.mul_pos (Nat.mul_pos D.host.QS_pos D.host.hyp.1.pos) D.host.hyp.2.1.pos
  have hqE : (D.host.q : ℝ) ≤ LevelStarExponents.condE D := by
    exact_mod_cast Nat.le_of_dvd hpos' ((dvd_mul_left _ _).mul_right _)
  have hdE : (D.host.d : ℝ) ≤ LevelStarExponents.condE D := by
    exact_mod_cast Nat.le_of_dvd hpos' (dvd_mul_left _ _)
  have hsE : ∀ l ∈ D.host.small, (l : ℝ) ≤ LevelStarExponents.condE D := fun l hl => by
    exact_mod_cast Nat.le_of_dvd hpos' (((Nat.dvd_of_mem_primeFactors hl).mul_right _).mul_right _)
  have hE1 : 1 ≤ (LevelStarExponents.condE D : ℝ) := hq1.trans hqE
  have hE36 : (LevelStarExponents.condE D : ℝ) ≤ (LevelStarExponents.condE D : ℝ) ^ 36 := le_self_pow₀ hE1 (by norm_num)
  have ht : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 150 := one_le_pow₀ (t_ge_one D)
  have hE : (LevelStarExponents.condE D : ℝ) ≤ lStar L := by
    have : (LevelStarExponents.condE D : ℝ) ^ 36 ≤ (LevelStarExponents.condE D : ℝ) ^ 36 * (D.R.t : ℝ) ^ 150 := by
      have : 0 ≤ (LevelStarExponents.condE D : ℝ) ^ 36 := by positivity
      nlinarith
    linarith
  exact ⟨hqE.trans hE, hdE.trans hE, fun l hl => (hsE l hl).trans hE⟩
end GlobalTheory.SpecialSmall
