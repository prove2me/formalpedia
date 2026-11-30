-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.VertForm.IsRep.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:14:12.903833+00:00
-- url     : https://prove2.me/submissions/5de09d09-62e4-45c3-b0e0-b6477524a4f6

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_34.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalDivisorDegree
import Theorems.hex_e9.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_aeval_xpow
import Theorems.hex_12.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_ym_add
import Theorems.hex_4e.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_mh_add
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_81.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_xpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.GeoModel
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.VertForm
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {y : (Σ k, J k) → Ω} {c : (k : K) → J k}
namespace GlobalTheory.CompanionTheory.Ar.VertForm
namespace IsRep
theorem _root_.solution {s s' : Ω} {d d' : K → ℕ} {G G' : MRing J} (h : IsRep y c s d G) (h' : IsRep y c s' d' G') :
    IsRep y c (s + s') (d + d') (G * xpow c d' + G' * xpow c d) :=
  ⟨mh_add (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul h.1 (isMultiHomog_xpow c d'))
      (by rw [add_comm d d']; exact ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul h'.1 (isMultiHomog_xpow c d)),
    by rw [map_add, map_mul, map_mul, aeval_xpow, aeval_xpow, h.2, h'.2, ym_add]; ring⟩
end IsRep
end GlobalTheory.CompanionTheory.Ar.VertForm
