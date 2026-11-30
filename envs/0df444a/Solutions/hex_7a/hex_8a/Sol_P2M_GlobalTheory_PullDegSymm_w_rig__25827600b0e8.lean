-- Prove2me | solution 1 for P2M_GlobalTheory_PullDegSymm_w_rig__25827600b0e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:37.780656+00:00
-- url     : https://prove2.me/submissions/8c58b395-fc21-441d-a0af-0afbf0c44ced

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
import Theorems.hex_cd.hex_2d.Thm_GlobalTheory_PullDegSymm_carriesAt_iff
import Theorems.hex_dd.hex_19.Thm_GlobalTheory_PullDegSymm_carriesAt_rev
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen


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
theorem _root_.solution (p : PullIdent (RingHom.id R) D D') :
    CarriesAt D'.P.L D.P.L (Finv p) (wInv p) (eSec D.P.A) (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D'.P.A)
      (F_one' p) 1 D.rig (LB.pullGen D'.P.L _ _ D'.rig (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R))) := by
  have es : GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D.P.A = eSec D.P.A := by
    rw [specOf_id', Category.id_comp]
  have es' : GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D'.P.A = eSec D.P.A ≫ Finv p := (F_one' p).symm
  have hq : (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D.P.A) ≫ Finv p = eSec D'.P.A := by
    rw [es, F_one' p, specOf_id', Category.id_comp]
  have H := carriesAt_rev p.w (Finv_F p) p.F_one hq 1 p.w_rig
  have h1 : 𝟙 (Spec (CommRingCat.of R)) ≫ GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [specOf_id', Category.id_comp]
  rw [carriesAt_iff] at H ⊢
  intro y j j' h₁ h₂
  have m₁ : Finv p ((GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D.P.A) y) ∈ D'.P.L.U j := by rw [es]; exact h₁
  have m₂ : (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ eSec D.P.A) y ∈ D.P.L.U j' := by rw [es]; exact h₂
  have e := H y j j' m₁ m₂
  have a₁ := gm_pullGen D'.P.L _ _ D'.rig (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) (𝟙 (Spec (CommRingCat.of R))) y
    (fun _ => j) (Set.mem_iInter.2 fun _ => (congrArg (fun f => f y ∈ D'.P.L.U j) es').mpr h₁)
  have a₂ := gm_pullGen D.P.L _ _ D.rig (GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) (𝟙 (Spec (CommRingCat.of R))) y
    (fun _ => j') (Set.mem_iInter.2 fun _ => m₂)
  rw [h1] at a₁ a₂
  exact a₁.trans (e.trans (congrArg₂ (· * ·) (by rw [es]) a₂))
end GlobalTheory.PullDegSymm
