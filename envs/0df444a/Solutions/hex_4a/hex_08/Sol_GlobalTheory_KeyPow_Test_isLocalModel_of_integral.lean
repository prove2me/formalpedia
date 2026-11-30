-- Prove2me | solution 1 for GlobalTheory.KeyPow.Test.isLocalModel_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:07:26.558945+00:00
-- url     : https://prove2.me/submissions/937541da-d5b5-45fd-9d0c-1d932ab1bbca

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
open NumberField IsDedekindDomain
namespace GlobalTheory.KeyPow.Test
theorem _root_.solution {K : Type} [Field K] [NumberField K] (x₀ : KeyIn (𝓞 K)) (x : KeyIn K)
    (h : KeyPB x x₀ (algebraMap (𝓞 K) K)) (𝔭 : HeightOneSpectrum (𝓞 K)) : IsLocalModel x 𝔭 1 1 := by
  let f : 𝓞 K →+* (𝔭.valuation K).integer :=
    (algebraMap (𝓞 K) K).codRestrict _ fun r => 𝔭.valuation_le_one r
  obtain ⟨y, hy⟩ := exists_keyPB_ring x₀ f
  have := x.P.isAb.comm
  refine ⟨_, _, inferInstance, inferInstance, _, inferInstanceAs (IsFractionRing (𝔭.valuation K).valuationSubring K),
    y, x.th, x.th_ne, x.v, x.basis, fun r => r.2, fun i => by rw [constFn, map_one, map_one, _root_.one_mul],
    fun i => ?_, KeyCancel.keyPB_cancel _ _ _ x₀ y x f _ hy h⟩
  convert (LieComb.lieComb_algebra K x.P.A x.P.g x.v x.basis.1).2.2.2.1 i using 1
  funext k
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]
end GlobalTheory.KeyPow.Test
