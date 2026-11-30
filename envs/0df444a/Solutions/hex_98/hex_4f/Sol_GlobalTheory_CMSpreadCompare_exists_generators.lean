-- Prove2me | solution 1 for GlobalTheory.CMSpreadCompare.exists_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:57.155762+00:00
-- url     : https://prove2.me/submissions/3d4f7e13-f1c3-43a7-a2c6-2f496988fae3

import Mathlib
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_27.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPicardGroup
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {R : Type} [CommRing R] {t : SAB H (Sp R)} {B B' : Over (Sp R)} [GrpObj B] [GrpObj B']
  {M : LB B.left} {M' : LB B'.left} {L : Submodule (𝓞 E) D.La} {ρ : R} {S S' : Set L} {φ : L → (B ⟶ t.G)}
namespace GlobalTheory.CMSpreadCompare
theorem _root_.solution (L : Submodule (𝓞 E) D.La) : ∃ T : Set L, T.Finite ∧ AddSubgroup.closure T = ⊤ := by
  have := D.fin
  have : IsNoetherian (𝓞 E) D.La := isNoetherian_of_isNoetherianRing_of_finite _ _
  have : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨T, h₁, h₂⟩ := (AddSubgroup.fg_iff _).1 (Module.Finite.iff_addGroup_fg.1 this).out
  exact ⟨T, h₂, h₁⟩
end GlobalTheory.CMSpreadCompare
