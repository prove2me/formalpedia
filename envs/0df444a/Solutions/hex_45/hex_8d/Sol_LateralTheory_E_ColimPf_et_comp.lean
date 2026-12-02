-- Prove2me | solution 1 for LateralTheory.E.ColimPf.et_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:48:56.629474+00:00
-- url     : https://prove2.me/submissions/bde58331-2ab9-443b-8c14-f07e647ae6e4

import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
import Definitions.hex_7d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.SHLocPf
open LateralTheory LateralTheory.E LateralTheory.E.ColimPf
namespace LateralTheory.E.ColimPf
theorem _root_.solution {A B C : CommRingCat.{0}} {g : A ⟶ B} {e : B ⟶ C} (hg : Et g) (he : Et e) : Et (g ≫ e) := by
  change (g ≫ e).hom.Etale
  rw [CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _ hg he
end LateralTheory.E.ColimPf
