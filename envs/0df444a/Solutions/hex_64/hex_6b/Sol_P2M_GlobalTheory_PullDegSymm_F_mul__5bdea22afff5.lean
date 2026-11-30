-- Prove2me | solution 1 for P2M_GlobalTheory_PullDegSymm_F_mul__5bdea22afff5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:07.688124+00:00
-- url     : https://prove2.me/submissions/125930dc-4474-4651-aeec-bbd6d6138039

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification (CarriesAt PullIdent)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullDegSymm
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}
namespace GlobalTheory.PullDegSymm
theorem _root_.solution (p : PullIdent (RingHom.id R) D D') : (μ[D.P.A]).left ≫ Finv p =
    pullback.map D.P.A.hom D.P.A.hom D'.P.A.hom D'.P.A.hom (Finv p) (Finv p) (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R))
      (cart' p).w.symm (cart' p).w.symm ≫ (μ[D'.P.A]).left := by
  rw [IsIso.comp_inv_eq, Category.assoc, p.F_mul, ← Category.assoc]
  have key : pullback.map D.P.A.hom D.P.A.hom D'.P.A.hom D'.P.A.hom (Finv p) (Finv p)
      (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) (cart' p).w.symm (cart' p).w.symm ≫
      pullback.map D'.P.A.hom D'.P.A.hom D.P.A.hom D.P.A.hom p.F p.F (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R))
        p.cart.w.symm p.cart.w.symm = 𝟙 _ := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, Finv_F, Category.comp_id]
    · erw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, Finv_F, Category.comp_id]
  rw [key]
  exact (Category.id_comp _).symm
end GlobalTheory.PullDegSymm
