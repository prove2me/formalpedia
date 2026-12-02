-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTTie.hk_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:18:47.640166+00:00
-- url     : https://prove2.me/submissions/636cf421-9410-428d-86e8-ba96a666e365

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.HTTie
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) (p : Cpt ξ) :
    Spec.map (CommRingCat.ofHom (genMap ξ p)) ≫ X.fromSpecStalk p.1 = ξ := by
  obtain ⟨q, hq⟩ := p
  have a := Scheme.SpecMap_stalkSpecializes_fromSpecStalk hq
  have b := Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ
  have c : Spec.map (CommRingCat.ofHom (genMap ξ ⟨q, hq⟩)) =
      Spec.map (Scheme.stalkClosedPointTo ξ) ≫ Spec.map (X.presheaf.stalkSpecializes hq) :=
    Spec.map_comp _ _
  rw [c, Category.assoc]
  exact (congrArg (fun m => Spec.map (Scheme.stalkClosedPointTo ξ) ≫ m) a).trans b
end GlobalTheory.CompanionTheory.Ar.HTTie
