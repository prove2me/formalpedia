-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.span_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:23.314551+00:00
-- url     : https://prove2.me/submissions/25f90b7a-934b-4483-a890-629a76d6966f

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_43.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieValAtBase
import Definitions.hex_92.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EigFrob
import Definitions.hex_1d.hex_80.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiEigVal
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_01.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_iff
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_valAt_iff
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_23.hex_08.Thm_PositivityTheory_HtPt_Ci_exists_base
import Theorems.hex_31.hex_ed.Thm_PositivityTheory_HtPt_Htat_lie_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution [IsCommMonObj G] (hξ : IsCptGen ξ) (hs : Smooth G.hom) (M : LieModel G ξ V) {R : Type}
    [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) (h : genPt ξ ⤳ centre z) {ER : Type}
    [AddCommGroup ER] [Module R ER] (MR : LieModel G z ER) :
    Submodule.span R {v | ∃ e, M.ValAt z e (MR.pt v)} = ⊤ := by
  obtain ⟨EA, _, _, ⟨MA⟩⟩ := lieModel_exists X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z))
  obtain ⟨j, hj, -, hjb⟩ := exists_base (A := X.presheaf.stalk (centre z)) (Scheme.stalkClosedPointTo z).hom _ z
    (LieTangent.spec_centre z) MA MR
  obtain ⟨i, hi, -, -⟩ := exists_base (genMap ξ ⟨centre z, h⟩) _ ξ
    (LieTangent.spec_genMap ξ ⟨centre z, h⟩) MA M
  obtain ⟨hf, hp⟩ := PositivityTheory.HtPt.Htat.lie_fin X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z)) EA MA
  have : Module.Free (X.presheaf.stalk (centre z)) EA := Module.free_of_flat_of_isLocalRing
  obtain ⟨bz, hbz⟩ := hjb hs _ (Module.finBasis _ EA)
  refine top_le_iff.1 (bz.span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨k, rfl⟩
  refine ⟨i (Module.finBasis _ EA k), (M.valAt_iff _ _ _).2 ⟨h, MA.pt _,
    (M.extends_iff _ _ _).2 ⟨MA.tan _, hi _⟩, ?_⟩⟩
  rw [hbz, hj]
end PositivityTheory.HtPt.Ci
