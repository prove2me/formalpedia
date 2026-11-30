-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SatModel.isVBOn_of_isFlagVBOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:35:06.459286+00:00
-- url     : https://prove2.me/submissions/3c76e1ef-da74-4064-bedc-0fa71d76ed63

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_ff.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelStatementHoldsStatement
import Definitions.hex_5c.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundlesStatement
import Definitions.hex_54.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinementStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Theorems.hex_87.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_flagStep_self
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SatModel
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {Li : Type} [AddCommGroup Li]
  [Module Ω Li]
namespace GlobalTheory.CompanionTheory.Ar.SatModel
theorem _root_.solution {L : Lat ξ Li} {T : Set (Cpt ξ)} {r : ℕ} {b₀ : Fin r → Li} (h : L.IsFlagVBOn T b₀) :
    L.IsVBOn T r (Submodule.span Ω (Set.range b₀)) := by
  intro p hp
  obtain ⟨U, hU, b, hb, hf⟩ := h p hp
  exact ⟨U, hU, b, by rw [← flagStep_self, ← flagStep_self, hb], hf⟩
end GlobalTheory.CompanionTheory.Ar.SatModel
