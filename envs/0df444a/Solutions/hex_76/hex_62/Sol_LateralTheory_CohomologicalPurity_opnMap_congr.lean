-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.opnMap_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:56.346132+00:00
-- url     : https://prove2.me/submissions/cd7181b6-c31c-4991-a491-cc1cf583a896

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {X' X : Scheme.{0}} {f g : X' ⟶ X} (e : f = g) (U' : X'.Opens) (U : X.Opens) (h : U' ≤ f ⁻¹ᵁ U)
    (h' : U' ≤ g ⁻¹ᵁ U) : opnMap f U' U h = opnMap g U' U h' := by
  subst e; rfl
end LateralTheory.CohomologicalPurity
