-- Prove2me | solution 1 for RootFieldNumerics.Cnt.countable_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:07.842535+00:00
-- url     : https://prove2.me/submissions/11119a6d-e4da-40d2-a1fa-ae72cb1fb003

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_3f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeData
import Definitions.hex_ce.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeLinearEquiv
import Definitions.hex_9e.hex_82.Def_Development_WeilBound_CoreStatements_FlagImmersions_CountableBall
import Theorems.hex_e9.hex_6d.Thm_RootFieldNumerics_Cnt_countable_hom
import Theorems.hex_48.hex_b0.Thm_RootFieldNumerics_Cnt_exists_hom
import Theorems.hex_a7.hex_c9.Thm_RootFieldNumerics_Cnt_ext_of_P
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_96.hex_21.Thm_GlobalTheory_KeyFam_SamePeriod_exists_hom
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open RootFieldNumerics.Cnt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g g' : ℕ} {Λ Λ' : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] [AddCommGroup Λ'] [Module (𝓞 E) Λ']
namespace RootFieldNumerics.Cnt
theorem _root_.solution (R : RiemLat E g Λ) :
    {φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) | φ '' Set.range R.P = Set.range R.P}.Countable := by
  have := countable_hom R R
  choose ga _ hga using fun φ : {φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) | φ '' Set.range R.P = Set.range R.P} =>
    exists_hom R R φ.1 φ.2
  refine Function.Injective.countable (f := ga) fun φ φ' h => Subtype.ext (ext_of_P R fun a => ?_)
  rw [← hga, ← hga, h]
end RootFieldNumerics.Cnt
