-- Prove2me | solution 1 for GlobalTheory.NLinkTyp.typePrime_size_terms_le_elementary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:11:07.755541+00:00
-- url     : https://prove2.me/submissions/224eea8c-5edb-4ceb-a4b6-420c60888892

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
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (n t r nV f η eta vdel constantSecondHub C1 x : ℝ) (hf : f = 2 * n) (hnV0 : 0 ≤ nV) (hnV : nV ≤ 2 * t)
    (hr0 : 0 ≤ r) (hr : r ≤ t) (he0 : 0 ≤ eta) (he : eta ≤ η) (ht1 : 1 ≤ t) (hte : t ≤ η) (hn1 : 1 ≤ n)
    (hnx : n ≤ x ^ C1) (htx : t ≤ x ^ C1) (hv0 : 0 ≤ vdel) (hv : vdel ≤ 2 * t) (hC68 : 0 ≤ constantSecondHub) (hC1 : 1 ≤ C1)
    (hx : 1 ≤ x) :
    4 * f * nV * (constantSecondHub * nV ^ 2 * (nV + eta + t)) + 2 * f * r ^ 2 + 4 * nV * vdel ≤
      (2000 * (constantSecondHub + 1) + 5 * C1) * x ^ (2000 * (constantSecondHub + 1) + 5 * C1) * η := by
  have hη1 : 1 ≤ η := ht1.trans hte
  have ht0 : 0 ≤ t := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hη0 : 0 ≤ η := by linarith
  have e1 : nV ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  have e2 : nV + eta + t ≤ 4 * η := by linarith
  have eT : constantSecondHub * nV ^ 2 * (nV + eta + t) ≤ constantSecondHub * (4 * t ^ 2) * (4 * η) := by
    have h0 : 0 ≤ nV + eta + t := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hC68) e2 h0 (by positivity)
  have A : 4 * f * nV * (constantSecondHub * nV ^ 2 * (nV + eta + t)) ≤ 256 * constantSecondHub * (n * t ^ 3) * η := by
    rw [hf]
    have h1 : 4 * (2 * n) * nV ≤ 4 * (2 * n) * (2 * t) := mul_le_mul_of_nonneg_left hnV (by positivity)
    have h2 : 0 ≤ constantSecondHub * nV ^ 2 * (nV + eta + t) := by
      have : 0 ≤ nV + eta + t := by linarith
      positivity
    calc 4 * (2 * n) * nV * (constantSecondHub * nV ^ 2 * (nV + eta + t))
        ≤ 4 * (2 * n) * (2 * t) * (constantSecondHub * (4 * t ^ 2) * (4 * η)) :=
          mul_le_mul h1 eT h2 (by positivity)
      _ = 256 * constantSecondHub * (n * t ^ 3) * η := by ring
  have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have B : 2 * f * r ^ 2 ≤ 4 * (n * t ^ 3) * η := by
    rw [hf]
    have h1 : r ^ 2 ≤ t ^ 2 := by nlinarith
    have h2 : n * t ^ 3 ≤ n * t ^ 3 * η := le_mul_of_one_le_right (by positivity) hη1
    nlinarith [mul_le_mul_of_nonneg_left h1 hn0, mul_le_mul_of_nonneg_left ht3 hn0]
  have Cc : 4 * nV * vdel ≤ 16 * (n * t ^ 3) * η := by
    have h1 : 4 * nV * vdel ≤ 4 * (2 * t) * (2 * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnV (by norm_num)) hv hv0 (by positivity)
    have h2 : t ^ 2 ≤ n * t ^ 3 := by nlinarith
    have h3 : n * t ^ 3 ≤ n * t ^ 3 * η := le_mul_of_one_le_right (by positivity) hη1
    nlinarith
  have hX0 : 0 ≤ x ^ C1 := Real.rpow_nonneg (by linarith) _
  have hnt : n * t ^ 3 ≤ x ^ (4 * C1) := by
    have : x ^ (4 * C1) = x ^ C1 * (x ^ C1) ^ 3 := by
      rw [show (4 : ℝ) * C1 = C1 + C1 * (3 : ℕ) by push_cast; ring, Real.rpow_add (by linarith),
        Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ x)]
    rw [this]
    exact mul_le_mul hnx (pow_le_pow_left₀ ht0 htx 3) (by positivity) hX0
  have hexp : x ^ (4 * C1) ≤ x ^ (2000 * (constantSecondHub + 1) + 5 * C1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hK : 256 * constantSecondHub + 20 ≤ 2000 * (constantSecondHub + 1) + 5 * C1 := by linarith
  have hxC0 : 0 ≤ x ^ (2000 * (constantSecondHub + 1) + 5 * C1) := Real.rpow_nonneg (by linarith) _
  have hsum : 4 * f * nV * (constantSecondHub * nV ^ 2 * (nV + eta + t)) + 2 * f * r ^ 2 + 4 * nV * vdel ≤
      (256 * constantSecondHub + 20) * (n * t ^ 3) * η := by nlinarith
  calc _ ≤ (256 * constantSecondHub + 20) * (n * t ^ 3) * η := hsum
    _ ≤ (2000 * (constantSecondHub + 1) + 5 * C1) * x ^ (2000 * (constantSecondHub + 1) + 5 * C1) * η := by
        apply mul_le_mul_of_nonneg_right _ hη0
        exact mul_le_mul hK (hnt.trans hexp) (by positivity) (by linarith)
end GlobalTheory.NLinkTyp
