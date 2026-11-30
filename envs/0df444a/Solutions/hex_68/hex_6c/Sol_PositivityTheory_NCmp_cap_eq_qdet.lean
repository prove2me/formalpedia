-- Prove2me | solution 1 for PositivityTheory.NCmp.cap_eq_qdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:36.798766+00:00
-- url     : https://prove2.me/submissions/c6c0e46a-7206-4af7-876b-5091fe6f4520

import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_5d.hex_02.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CapEqQdet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option synthInstance.maxHeartbeats 200000
namespace PositivityTheory.NCmp
theorem _root_.solution {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] (a : ℕ)
    (τ : E →+* ℂ) (u : ℂ) :
    (GlobalTheory.CuspRep.cap (a := a) τ u : Module.End ℂ (GlobalTheory.CuspRep.Sm E a)) =
      Formalism.REAL.qdet (GlobalTheory.CuspRep.Eop (a := a) τ) (u + ((a : ℂ) - 1) / 2) :=
  rfl
end PositivityTheory.NCmp
