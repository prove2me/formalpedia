-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.isDominant_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:53:33.353431+00:00
-- url     : https://prove2.me/submissions/dcf1304f-ee77-49ec-bd07-f3724b88f36c

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {n' m : ℕ} {lam mu : Fin n' → Fin (m + 1) → ℤ} (h1 : IsDominant lam) (h2 : IsDominant mu) :
    IsDominant (lam + mu) := by
  intro s
  exact (h1 s).add (h2 s)
end Formalism.MainNotions.Pf14
