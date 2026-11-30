-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:41:46.405653+00:00
-- url     : https://prove2.me/submissions/5b1a1823-1904-4c24-8a35-9d8142df6305

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_42.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedDegreeFormulaStatement
import Definitions.hex_1f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExistStatement
import Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGenericStatement
import Definitions.hex_f3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZeroStatement
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlagStatement
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBoundStatement
import Definitions.hex_69.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBoundStatement
import Definitions.hex_08.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormulaStatement
import Definitions.hex_7b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbeddingStatement
import Definitions.hex_99.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbeddingStatement
import Definitions.hex_13.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLiftStatement
import Definitions.hex_e7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndepStatement
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormula
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GroundTheory.Heights₂.Heights
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {K : Type} {J : K → Type}
    {y : (Σ k, J k) → Ω} {G : Over X} [GrpObj G] {Li : Type} [AddCommGroup Li] [Module Ω Li] {M : LieModel G ξ Li}
    (h : LieMetric M y) {L : Type} [Field L] [NumberField L] {z : Sp (𝓞 L) ⟶ X} {B : HermitianBundle.{0} L}
    {MB : LieModel G z B.carrier} (hfib : IsFibre (fun z v w c => c = h.ip z v w) z B MB) (σ : L →+* ℂ) {n : ℕ}
    (g : Fin n → B.carrier) (v : Fin n → (epsAt (spMap (σ.comp (algebraMap (𝓞 L) L)) ≫ z) ⟶ G))
    (hl : ∀ a, MB.Lifts (σ.comp (algebraMap (𝓞 L) L)) (𝟙 G.left) (g a) (v a)) :
    B.gramDet σ g = (gramAt h _ v).det := by
  unfold HermitianBundle.gramDet gramAt
  congr 1
  ext a b
  exact hfib σ (g a) (g b) (v a) (v b) (hl a) (hl b)
end GlobalTheory.CompanionTheory.Ar.RootHt
