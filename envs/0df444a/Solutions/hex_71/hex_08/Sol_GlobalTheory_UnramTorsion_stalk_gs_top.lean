-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.stalk_gs_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:41.620556+00:00
-- url     : https://prove2.me/submissions/526fdfb5-52af-4f1c-8351-022ae2016f70

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {X Y : Scheme.{0}} {L : LB X} {W F : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [Field F]
namespace GlobalTheory.UnramTorsion
theorem _root_.solution {A S : Type} [CommRing A] [CommRing S] [IsLocalRing S] (f : A →+* S) (a : A) :
    (stalkClosedPointIso (CommRingCat.of S)).hom.hom
      (gs (spMap f) (closedPoint S) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) = f a := by
  have e1 := congrArg (fun q => q.hom (((Spec.map (CommRingCat.ofHom f)).app ⊤).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))) (germ_stalkClosedPointIso_hom (CommRingCat.of S))
  have e2 := congrArg (fun q => q.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
  have e3 := congrArg (fun q => q.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  exact (congrArg (stalkClosedPointIso (CommRingCat.of S)).hom.hom (gs_eq (spMap f) (closedPoint S) ⊤ trivial _)).trans
    (e1.trans (e2.trans (congrArg f e3)))
end GlobalTheory.UnramTorsion
