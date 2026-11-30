-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.ccL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:21.32406+00:00
-- url     : https://prove2.me/submissions/95056395-b4a4-494b-856f-44542c5f3e1f

import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution {σ : Type} (F : MvPolynomial σ K) : ccL K σ F = constantCoeff F := rfl
end Formalism.MainNotions.G.Inhab
