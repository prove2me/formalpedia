-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.RelK.kk_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T04:31:55.019739+00:00
-- url     : https://prove2.me/submissions/c11b4c14-d2ad-4762-b372-22226c42c085

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_8c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamiliesGlueToBundleStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_43.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparisonStatement
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleIntersectionSymmetryStatement
import Definitions.hex_74.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFactsStatement
import Definitions.hex_c5.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBundleIntersectionStatement
import Definitions.hex_8d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermuted
import Theorems.hex_63.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_mem_vanSub
import Theorems.hex_58.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_mem_kk
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RelK
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] {n : ℕ} {Sg : Type}
  {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s)
variable [Fintype F] {R : Subalgebra o Ω} {p : ℕ} {w : Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.RelK
theorem _root_.solution (hb : D.Base R p w) (τ : Sg) : D.kk τ n = mulLat (p : Ω) (dotDual R (D.lie τ)) := by
  ext m
  rw [mem_kk, ← (hb.th τ).2.2 m]
  constructor
  · rintro ⟨g, hg, hv⟩
    have : g = 0 := funext fun y => mem_vanSub.1 hv y fun j hj => absurd j.2 (not_lt.2 hj)
    rwa [this] at hg
  · intro h
    exact ⟨0, h, (vanSub Ω F n n).zero_mem⟩
end GlobalTheory.CompanionTheory.Ar.Num.RelK
