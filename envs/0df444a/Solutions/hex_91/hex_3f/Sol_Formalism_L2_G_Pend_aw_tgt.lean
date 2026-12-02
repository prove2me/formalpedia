-- Prove2me | solution 1 for Formalism.L2.G.Pend.aw_tgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:29.797154+00:00
-- url     : https://prove2.me/submissions/6c7c1dc9-2eea-46db-808b-5ec68ac80c97

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution : ∀ v j (La : X.Lt j) (La' : X.Lt (j + 1))
    (L'' : Submodule ((X.Pj (j + 1)).W (X.vJ (j + 1) v))
      (Fin ((X.Pj (j + 1)).m + 1) → (X.Pj (j + 1)).Qq (X.vJ (j + 1) v))),
    aw X v j La (La'.1, Function.update La'.2 (X.vJ (j + 1) v) L'') = aw X v j La La' := by
  intro v j La La' L''
  exact congrArg (fun M => ((La.1, Function.update La.2 (X.vJ j v) ⊥), (La'.1, M)))
    (Function.update_idem _ _ _)
end Formalism.L2.G.Pend
