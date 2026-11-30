-- Prove2me | solution 1 for Formalism.NG.vccSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T11:09:43.185145+00:00
-- url     : https://prove2.me/submissions/ac8e93a6-ab9e-4361-8219-3bdc12e8f1ff

import Definitions.hex_c0.hex_e3.Def_Formalism_CharacterColumnKernels_StatementN
import Definitions.hex_c5.hex_93.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_VccSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.NG
namespace Formalism.NG
theorem _root_.solution : StatVccSpan := by
  intro O _ _ _ X T Z x y hy
  induction hy using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, rfl⟩ := hs
    exact iInf₂_le c hc
  | zero => simp
  | add a b _ _ ha hb =>
    exact le_trans (le_min ha hb) IsDiscreteValuationRing.addVal_add
  | smul r a _ ha =>
    rw [smul_eq_mul, IsDiscreteValuationRing.addVal_mul]
    exact le_trans ha le_add_self
end Formalism.NG
