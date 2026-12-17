-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrRef.archBetween_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:40:31.193312+00:00
-- url     : https://prove2.me/submissions/b47c9bdd-5659-4071-998b-c26b7f0db643

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapCompStatement
import Definitions.hex_42.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootTowerUniformHeightBoundStatement
import Definitions.hex_57.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareThirdStatement
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_fa.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimes
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrRef
namespace GlobalTheory.CompanionTheory.Ar.OrRef
theorem _root_.solution {Ψ : Type} [Fintype Ψ] {N : ℕ} {M R : Top.RootModel Ψ N} {i : R.Ω →+* M.Ω}
    {u : Option (Ψ × Fin N) → M.Ω} {t : ℝ} {lam : Top.Wt Ψ N} {s lo hi lo' hi' : ℝ}
    (h : Ht.ArchBetween M R i u t lam s lo hi) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    Ht.ArchBetween M R i u t lam s lo' hi' :=
  fun z hz val hv => Set.Icc_subset_Icc hl hh (h z hz val hv)
end GlobalTheory.CompanionTheory.Ar.OrRef
