-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.FlatGen.exists_cptOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:03:26.856081+00:00
-- url     : https://prove2.me/submissions/094b023f-5df3-48b1-ad7a-d6e0c5fcf9ab

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_22.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBoundStatement
import Definitions.hex_d7.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsClopenIrreducibleCptStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_90.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPoint
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponentStatement
import Definitions.hex_1f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparisonStatement
import Definitions.hex_4c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCmTypeLatticeComparison
import Definitions.hex_9e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffBaseChangeCompat
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagDegreeStatement
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Definitions.hex_b7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatUnitOfSplitRootLines
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5a.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_GenPtModel_genPt_mem_genericPoints
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_55.hex_94.Thm_GlobalTheory_T_exists_clopen_irreducible_cpt
import Theorems.hex_4c.hex_42.Thm_GlobalTheory_T_generic_point_factors_open
import Theorems.hex_04.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
import Theorems.hex_bb.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_cmon_50792c0939e4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.FlatGen
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres (homog_cmon aeval_cmon)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Ht.FlatGen
theorem _root_.solution [NumberField c.F] (Y : Model Xo c (algebraMap (𝓞 c.F) c.F))
    (hβ : Function.Injective (algebraMap (𝓞 c.F) c.F) ∧ IsNoetherianRing (𝓞 c.F) ∧
      ∀ x : c.F, ∃ a b : 𝓞 c.F, algebraMap (𝓞 c.F) c.F b ≠ 0 ∧ x * algebraMap (𝓞 c.F) c.F b = algebraMap (𝓞 c.F) c.F a)
    {Ω₀ : Type} [Field Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X) (hg : IsCptGen ξ₀) :
    ∃ (U : Set (Xo.XF c)) (Z : CptOver Y U), genPt ξ₀ = genPt (Z.ξ₀ ≫ Y.j) := by
  have hgen := GlobalTheory.CompanionTheory.Ar.GenPtModel.genPt_mem_genericPoints E H D l Xo c Y Ω₀ ξ₀ hg
  obtain ⟨y₀, hy₀⟩ := GlobalTheory.T.generic_point_factors_open E H D l Xo c Y Ω₀ ξ₀ hgen
  obtain ⟨U, Z, hu, -, -⟩ := GlobalTheory.T.exists_clopen_irreducible_cpt E H D l Xo c _ _ Y (genPt y₀) hβ
  refine ⟨U, Z, ?_⟩
  have h₁ : genPt Z.ξ₀ ⤳ genPt y₀ := (Z.closure _).1 hu
  have h₂ : genPt (Z.ξ₀ ≫ Y.j) ⤳ genPt ξ₀ := by
    rw [hy₀]
    exact h₁.map Y.j.continuous
  have hmax : Maximal IsIrreducible (closure {genPt ξ₀}) := hgen
  have hsub := specializes_iff_closure_subset.1 h₂
  have hle := hmax.le_of_ge isIrreducible_singleton.closure hsub
  exact (inseparable_iff_closure_eq.2 (hsub.antisymm hle)).eq
end GlobalTheory.CompanionTheory.Ar.Ht.FlatGen
