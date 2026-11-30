-- Prove2me | solution 1 for GlobalTheory.CMSpreadCompare.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:26:17.292299+00:00
-- url     : https://prove2.me/submissions/c118bf0f-dc09-4ded-8e24-b5c702dece5a

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CMUniformizationSpread
import Definitions.hex_7d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyBaseChange
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {k R : Type} [CommRing k] [CommRing R] {X : Scheme.{0}} {a : k →+* R} {y : Sp R ⟶ X}
  {T : SAB H X} {t : SAB H (Sp R)} (m : SABMap t T y)
variable {A : Over (Sp k)} {φ : curveOver A a y ⟶ T.G} {φ' : (Over.pullback (spMap a)).obj A ⟶ t.G}
namespace GlobalTheory.CMSpreadCompare
theorem _root_.solution {Z : Scheme.{0}} {s : Z ⟶ Sp R} (p : Over.mk (s ≫ spMap a) ⟶ A) :
    ∃ x : Over.mk s ⟶ (Over.pullback (spMap a)).obj A, p.left = x.left ≫ pullback.fst A.hom (spMap a) :=
  ⟨Over.homMk (pullback.lift p.left s (Over.w p)) (pullback.lift_snd _ _ _), (pullback.lift_fst _ _ _).symm⟩
end GlobalTheory.CMSpreadCompare
