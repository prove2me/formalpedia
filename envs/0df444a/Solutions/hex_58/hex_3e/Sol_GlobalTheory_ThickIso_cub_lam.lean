-- Prove2me | solution 1 for GlobalTheory.ThickIso.cub_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:53:34.889391+00:00
-- url     : https://prove2.me/submissions/005f0e40-d742-4361-bf85-4ee798d5029c

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_30.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cub_pull
import Theorems.hex_79.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubeMap_comp_proj_three
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
namespace GlobalTheory.ThickIso
theorem _root_.solution (hG : GlobalFnsSt) {T : Over (Spec (CommRingCat.of R))} {z : T.left} {J J'} (hJ : Good D.P.L z J)
    (hJ' : Good D'.P.L z J') (a b c : T ⟶ D'.P.A) :
    cubV D.cub z J (a ≫ abHom hD) (b ≫ abHom hD) (c ≫ abHom hD) * lam hD z J J' (a * b) c =
      lam hD z J J' a c * lam hD z J J' b c * cubV D'.cub z J' a b c := by
  have hp := cub_pull hG hD hJ hJ' a b c
  have e1 : cubV D.cub z J (a ≫ abHom hD) (b ≫ abHom hD) (c ≫ abHom hD) =
      val (L := D.P.L) (φ := thφ D.P.A (x3 D.P.A)) (ε := thε) D.cub.t
        ((lift a (lift b c)).left ≫ (cubeMapOf (pull_grp hD)).F3) z J := by
    unfold cubV
    congr 1
    apply hom_ext_triple
    intro i
    rw [Category.assoc, cubeMap_comp_proj_three]
    clear hp hJ hJ'
    rw [← Category.assoc, ← Over.comp_left, ← Over.comp_left]
    fin_cases i <;>
      simp only [x3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, lift_fst, lift_snd_assoc, lift_fst,
        lift_snd, Over.comp_left, abHom_left] <;>
      rfl
  have hP : (∏ I : thK, gw hD.w ((lift a (lift b c)).left ≫ thφ D'.P.A (x3 D'.P.A) I) z
        (J (((lift a (lift b c)).left ≫ thφ D'.P.A (x3 D'.P.A) I) ≫ (cubeMapOf (pull_grp hD)).F))
        (J' ((lift a (lift b c)).left ≫ thφ D'.P.A (x3 D'.P.A) I)) ^ thε I) =
      om hD.w z J J' (a * b * c).left * (om hD.w z J J' (a * b).left)⁻¹ * (om hD.w z J J' (a * c).left)⁻¹ *
        (om hD.w z J J' (b * c).left)⁻¹ * om hD.w z J J' a.left * om hD.w z J J' b.left *
        om hD.w z J J' c.left * (om hD.w z J J' (1 : T ⟶ D'.P.A).left)⁻¹ :=
    prod_cub a b c (fun q => om hD.w z J J' q)
  rw [e1, hp, hP]
  unfold lam
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.ThickIso
