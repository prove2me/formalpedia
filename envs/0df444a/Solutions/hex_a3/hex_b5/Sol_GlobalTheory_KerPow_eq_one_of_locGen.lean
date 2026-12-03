-- Prove2me | solution 1 for GlobalTheory.KerPow.eq_one_of_locGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:26.582928+00:00
-- url     : https://prove2.me/submissions/d0de6389-23ab-405c-97d1-6ae1696dcfe8

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Theorems.hex_27.hex_6f.Thm_GlobalTheory_KerPow_locGen_iff
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_17.hex_6b.Thm_GlobalTheory_KerPow_whisker_translPt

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KerPow
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.KerPow
theorem _root_.solution {L : LB A.left} (hK : KTriv A L) {T : Over S} (y : T ⟶ A)
    (H : LocGen L (K := Fin 2) (fst T A).left ![(translPt A y).left, (snd T A).left] ![1, -1]) : y = 1 := by
  have loc : ∀ (R : CommRingCat.{0}) (f : Spec R ⟶ T.left), f ≫ y.left = f ≫ (1 : T ⟶ A).left := by
    intro R f
    let g : Over.mk (f ≫ T.hom) ⟶ T := Over.homMk f rfl
    have H' := H.baseChange (π' := (fst (Over.mk (f ≫ T.hom)) A).left) (g ▷ A).left f
      (congrArg (fun q => q.left) (whiskerRight_fst g A))
      (φ' := ![(translPt A (g ≫ y)).left, (snd _ A).left]) (fun k => by
        fin_cases k
        · exact congrArg (fun q => q.left) (whisker_translPt g y)
        · exact congrArg (fun q => q.left) (whiskerRight_snd g A))
    have e : g ≫ y = 1 := hK R (f ≫ T.hom) (g ≫ y) ((locGen_iff _ _ _).2 H')
    exact congrArg (fun q => q.left) (e.trans (MonObj.comp_one g).symm)
  ext1
  exact T.left.affineCover.hom_ext _ _ fun i => loc _ (T.left.affineCover.f i)
end GlobalTheory.KerPow
