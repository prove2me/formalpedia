-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.isTanAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:28:03.264455+00:00
-- url     : https://prove2.me/submissions/abd33c37-da0f-4610-a974-83bd39fd195e

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_a5.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_one_left_comp
import Theorems.hex_61.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_comp_fst_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (v : epsAt y ⟶ G') :
    IsTanAt G (y ≫ f) (tanMap h y v) ↔ IsTanAt G' y v := by
  unfold IsTanAt
  rw [← one_left_comp h y, tanMap_left]
  constructor
  · intro e
    refine left_eq_of_comp h ?_ ?_
    · rw [Category.assoc]; exact e
    · have h1 : v.left ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ y := Over.w v
      have h2 : (1 : Over.mk y ⟶ G').left ≫ G'.hom = y := Over.w _
      rw [Category.assoc, h1, h2]
      exact comp_fst_hom y
  · intro e
    rw [← Category.assoc, e]
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
