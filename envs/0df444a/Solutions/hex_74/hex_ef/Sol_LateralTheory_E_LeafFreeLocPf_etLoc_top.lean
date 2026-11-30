-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.etLoc_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:36.20696+00:00
-- url     : https://prove2.me/submissions/8aff2658-e09e-4fe1-b813-0f075d83f86b

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf
namespace LateralTheory.E.LeafFreeLocPf
theorem _root_.solution {T : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ T) → Prop} (h : ∀ V k, P V k) : EtLoc T P :=
  ⟨⊤, GrothendieckTopology.top_mem _ _, fun V k _ => h V k⟩
end LateralTheory.E.LeafFreeLocPf
