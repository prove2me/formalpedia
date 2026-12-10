-- Prove2me | solution 1 for GlobalTheory.exists_isFnPow_isThetaFn_of_isAH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:49:14.193483+00:00
-- url     : https://prove2.me/submissions/33184b67-18df-44e4-be35-192163f0d58c

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_c4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowEqThetaLevelChar
import Definitions.hex_a2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionSectionPower
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_72.hex_7e.Thm_GlobalTheory_AmpleFibre_exists_fn
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_38.hex_2e.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_fn
import Theorems.hex_01.hex_a7.Thm_GlobalTheory_MulFinite_exists_fn
import Theorems.hex_70.hex_bb.Thm_GlobalTheory_PullAmpleFinite_exists_fn
import Theorems.hex_2d.hex_43.Thm_GlobalTheory_RankZero_exists_fn
import Theorems.hex_6f.hex_aa.Thm_GlobalTheory_ThetaBundleSec_exists_fn
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (g : ℕ) (u : HolUnif A L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ), L.IsLB → u.IsAH Hm χ → ∀ (N : ℕ) (s : (lbPow L N).Sec), ∃ θ : (Fin g → ℂ) → ℂ, u.IsFnPow N s θ ∧ u.IsThetaFn Hm χ N θ := by
  intro A _ L g u Hm χ hL hAH N s
  obtain ⟨θ, hd, hfn, -, hper⟩ := GlobalTheory.ThetaBundleSec.exists_fn u hL N s
  refine ⟨θ, hfn, hd, fun l z => hper z (z + l) _ ?_ fun i hi => hAH.2.2.2 l i z hi⟩
  rw [u.ex_add, (u.ker l).2 l.2, _root_.mul_one]
end GlobalTheory
