-- Prove2me | solution 1 for GlobalTheory.CubCompare.genWt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:38.818939+00:00
-- url     : https://prove2.me/submissions/611e8898-6b36-4b61-8137-5cfda7629f20

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_17.hex_8d.Thm_GlobalTheory_CubCompare_isWt_iff_germ
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
namespace GlobalTheory.CubCompare
theorem _root_.solution (Q : TQ G X) {N : LB Q.B.left} (hN : N.IsLB) (u : LB.Gen (N.pull Q.q.left)) (χ : X) :
    Q.GenWt N u χ ↔ IsWeightGen Q.i χ N (K := PUnit) (fun _ => Q.q.left) (fun _ => 1) u := by
  have := Q.q_hom
  have e : ∀ (T : Over S) (t : T ⟶ splitTorus S X) (x : T ⟶ G),
      ((t ≫ Q.i) * x).left ≫ Q.q.left = x.left ≫ Q.q.left := fun T t x =>
    congrArg (fun q => q.left) (act_comp Q.isKernel.w t x)
  have key : ∀ (T : Over S) (z : T.left) (t : T ⟶ splitTorus S X) (x : T ⟶ G) (J) (j : PUnit → N.ι),
      J (x.left ≫ Q.q.left) = j PUnit.unit → x.left z ∈ (N.pull Q.q.left).U j →
      ((t ≫ Q.i) * x).left z ∈ (N.pull Q.q.left).U j →
      (val u ((t ≫ Q.i) * x).left z J = charV χ z t * val u x.left z J ↔
        gs ((t ≫ Q.i) * x).left z _ (u.s j).val = (charV χ z t).val * gs x.left z _ (u.s j).val) := by
    intro T z t x J j hj h h'
    rw [val_of u _ z J j (fun _ => by rw [e]; exact hj), val_of u x.left z J j (fun _ => hj), gs_unit _ z _ h',
      gs_unit _ z _ h, ← Units.val_mul, Units.val_inj]
    rfl
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun _ => e, fun T z J hJ t x => ?_⟩
    have m : x.left z ∈ (N.pull Q.q.left).U (fun _ => J (x.left ≫ Q.q.left)) := mem_pull.2 (hJ _)
    have m' : ((t ≫ Q.i) * x).left z ∈ (N.pull Q.q.left).U (fun _ => J (x.left ≫ Q.q.left)) := by
      rw [← e T t x]; exact mem_pull.2 (hJ _)
    exact (key T z t x J _ rfl m m').2 ((isWt_iff_germ _ _ _ _).1 (h _) T z t x m m')
  · intro h
    refine ⟨h.gen, fun j => (isWt_iff_germ _ _ _ _).2 fun T z t x m m' => ?_⟩
    obtain ⟨J, hJ, hj⟩ := exists_good N hN z (K := PUnit) (fun _ => x.left ≫ Q.q.left) j (fun _ _ _ => rfl)
      (fun _ => (mem_pull (F := Q.q.left)).1 m)
    exact (key T z t x J j (hj _) m m').1 (h.weight T z J hJ t x)
end GlobalTheory.CubCompare
