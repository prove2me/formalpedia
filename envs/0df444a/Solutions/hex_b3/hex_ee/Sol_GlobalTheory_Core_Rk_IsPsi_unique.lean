-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IsPsi.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:31.35146+00:00
-- url     : https://prove2.me/submissions/d714f15c-2298-41ce-bc17-d48a7909a8ec

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace IsPsi
theorem _root_.solution {Ψ Ψ'} (h : IsPsi D u Ψ) (h' : IsPsi D u Ψ') : Ψ = Ψ' :=
  LinearMap.ext fun x => (D.fm u).ptEmb_inj ((h x).trans (h' x).symm)
end IsPsi
end GlobalTheory.Core.Rk
