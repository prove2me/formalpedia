-- Prove2me | solution 1 for P2M_LateralTheory_E_SpreadPf_Lift_map___map_c91be8b70ef0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:57:48.465329+00:00
-- url     : https://prove2.me/submissions/22b0726d-70cd-464b-bfb5-b6bd38cd7184

import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
import Definitions.hex_7a.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_LiftPolys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Lift
variable {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}
namespace LateralTheory.E.SpreadPf.Lift
theorem _root_.solution {σ : Type} {j k : J} (u : j ⟶ k) (q : MvPolynomial σ (D.obj j)) :
    MvPolynomial.map (c.ι.app k).hom (MvPolynomial.map (D.map u).hom q) = MvPolynomial.map (c.ι.app j).hom q := by
  rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, c.w]
end LateralTheory.E.SpreadPf.Lift
