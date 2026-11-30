-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IsPer.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:20.98108+00:00
-- url     : https://prove2.me/submissions/fd298087-24c8-49c6-acd3-a086abdf4a4b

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
variable (Am : AmbForm D (RowSide.sharp D))
namespace GlobalTheory.Core.Rk
namespace IsPer
theorem _root_.solution {e e'} (h : IsPer D u Am e) (h' : IsPer D u Am e') : e = e' :=
  LinearEquiv.ext fun x => LinearMap.ext fun z => D.what₂.embLL.injective ((h x z).trans (h' x z).symm)
end IsPer
end GlobalTheory.Core.Rk
