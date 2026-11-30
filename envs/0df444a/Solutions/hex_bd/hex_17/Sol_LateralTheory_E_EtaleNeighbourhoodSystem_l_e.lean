-- Prove2me | solution 1 for LateralTheory.E.EtaleNeighbourhoodSystem.l_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:07:48.317837+00:00
-- url     : https://prove2.me/submissions/bb6c415d-5891-4c0f-bea6-dd283daa076e

import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
import Definitions.hex_ff.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSysOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf LateralTheory.E.LeafSHPtPf LateralTheory.E.StrictHenselianNeighbourhood
open LateralTheory LateralTheory.E LateralTheory.E.EtaleNeighbourhoodSystem
variable {B : Scheme.{0}} {U : B.Etale} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (CommRingCat.of Ω) ⟶ U.left) (Q : Set (Fb s).Elements) [Small.{0} Q]
variable (haff : ∀ j ∈ Q, IsAffine j.1.left)
include haff
namespace LateralTheory.E.EtaleNeighbourhoodSystem
theorem _root_.solution (j : (Jc s Q)ᵒᵖ) : l s Q haff j ≫ e s Q haff j = pt s Q j.unop := by
  unfold l e
  exact (Category.assoc _ _ _).trans ((congrArg (pt s Q j.unop ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
end LateralTheory.E.EtaleNeighbourhoodSystem
