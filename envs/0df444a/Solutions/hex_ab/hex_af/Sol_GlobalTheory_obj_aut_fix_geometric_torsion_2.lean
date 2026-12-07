-- Prove2me | solution 2 for GlobalTheory.obj_aut_fix_geometric_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:51:58.650506+00:00
-- url     : https://prove2.me/submissions/000eed06-7784-4893-a896-ebb72ab124df

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqCompSectionOfSurjectiveAppTop
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CompAutEqOfSerreBaseChange
import Definitions.hex_b1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixTorsionOfForallGeometric
import Theorems.hex_12.hex_a0.Thm_GlobalTheory_ObjRigid_fix_torsion
import Theorems.hex_ae.hex_44.Thm_GlobalTheory_ObjRigid_weil_eq_of_iso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_unitOn_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
namespace GlobalTheory
theorem _root_.solution {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}}
    {s : S ⟶ Sp B} (o : Obj D l b s) (θ : o.t.G ≅ o.t.G) [IsMonHom θ.hom]
    (hact : ∀ a, o.t.act.act a ≫ θ.hom = θ.hom ≫ o.t.act.act a)
    (hL : LBIso o.t.PP.L (o.t.PP.L.pull θ.hom.left)) (heta : ∀ a, o.eta a ≫ θ.hom = o.eta a)
    (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S) (y : Over.mk x ⟶ o.t.G)
    (hy : y ^ l.M = 1) : y ≫ θ.hom = y := by
  obtain ⟨w, hw⟩ := hL
  obtain ⟨-, I, -, -, hI⟩ := o.geom k x (Spec.preimage (x ≫ s)).hom (Spec.map_preimage _).symm
  refine ObjRigid.fix_torsion l I (IsMonHom.monoidHom θ.hom (Over.mk x)) (fun a z => ?_)
    (fun z z' c c' h h' => ?_) (fun a ha => ?_) y hy
  · show (z ≫ _) ≫ θ.hom = (z ≫ θ.hom) ≫ _
    rw [Category.assoc, hact, Category.assoc]
  · have : Subsingleton (Over.mk x).left := inferInstanceAs (Subsingleton (Sp k))
    exact H1.unitOn_injective
      (ObjRigid.weil_eq_of_iso (T := Over.mk x) o.t.PP.isLB θ w hw _ z z' _ _ h h')
  · show _ ≫ θ.hom = _
    rw [← hI a ha, Category.assoc, heta]
end GlobalTheory
