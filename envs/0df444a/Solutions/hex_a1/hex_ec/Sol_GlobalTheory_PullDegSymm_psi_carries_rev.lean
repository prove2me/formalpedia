-- Prove2me | solution 1 for GlobalTheory.PullDegSymm.psi_carries_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:54:46.725501+00:00
-- url     : https://prove2.me/submissions/a1c55013-c217-44f2-9144-fa2c19b980d4

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_d1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegIdentitySymm
import Theorems.hex_9b.hex_99.Thm_GlobalTheory_PullDegSymm_psiOn_carries_pullbackIdent_reverse_of_pmaps
import Theorems.hex_32.hex_ee.Thm_P2M_GlobalTheory_PullDegSymm_c_eq__fa53aa95fbe0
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
open GlobalTheory.PullDegSymm
open GlobalTheory GlobalTheory.PullDegSymm
namespace GlobalTheory.PullDegSymm
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) (p : PullIdent (RingHom.id R) D D')
    (W : (Spec (CommRingCat.of R)).Opens) (ψW : PsiOn D W) (g : (TK R).left ⟶ (TW W).left)
    (hg : g ≫ W.ι = jK R ≫ GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) (ψW' : PsiOn D' W),
    (∀ χ : D'.X, PMaps p.w (K := PUnit) (fun _ => (toUnit (TW W) ≫ D'.c χ).left)
      (fun _ => (toUnit (TW W) ≫ D.c (p.xe χ)).left) (fun _ => -1) (ψW'.psi χ) (ψW.psi (p.xe χ)) (𝟙 _)) →
    ∀ χ : D.X, CarriesAt D'.P.L D.P.L (GlobalTheory.PullDegSymm.Finv p) (GlobalTheory.PullDegSymm.wInv p) (D.xK χ)
      (g ≫ (toUnit (TW W) ≫ D'.c (p.xe.symm χ)).left)
      (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.ptK_comp (RingHom.id R) (GlobalTheory.PullDegSymm.Finv p) (D'.c (p.xe.symm χ)) (D.c χ)
        (GlobalTheory.PullDegSymm.c_eq' p χ) W g hg) (-1) (D.psi χ) (LB.pullGen D'.P.L _ _ (ψW'.psi (p.xe.symm χ)) g) := fun R _ _ D D' p W ψW g hg ψW' hψ χ =>
  psiOn_carries_pullbackIdent_reverse_of_pmaps p ψW hg ψW' hψ χ (p.xe.symm χ) (p.xe.apply_symm_apply χ) _
end GlobalTheory.PullDegSymm
