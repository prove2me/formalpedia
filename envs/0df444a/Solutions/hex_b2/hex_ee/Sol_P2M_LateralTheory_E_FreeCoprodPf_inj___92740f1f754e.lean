-- Prove2me | solution 1 for P2M_LateralTheory_E_FreeCoprodPf_inj___92740f1f754e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:20.883153+00:00
-- url     : https://prove2.me/submissions/51a94a55-e5a3-4979-85f8-22557b55afd2

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_4e.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_FreeCoprodPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.FreeCoprodPf
variable {ι : Type} (X : ι → Scheme.{0})
namespace LateralTheory.E.FreeCoprodPf
theorem _root_.solution (j : ι) : inj X j ≫ φ X = yoneda.map (Sigma.ι X j) := rfl
end LateralTheory.E.FreeCoprodPf
