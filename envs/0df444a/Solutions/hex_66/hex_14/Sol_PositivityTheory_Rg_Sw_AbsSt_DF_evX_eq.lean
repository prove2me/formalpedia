-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.DF.evX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:01.313723+00:00
-- url     : https://prove2.me/submissions/e152fa7d-74d6-45f4-a2a2-492c70181950

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
import Definitions.hex_5e.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestExtra
import Definitions.hex_49.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousEvX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.DF
theorem _root_.solution (P : PX m n) (x : Fin m → Fin n → ℂ) : evX P x = MvPolynomial.eval (ept x) P := rfl
end PositivityTheory.Rg.Sw.AbsSt.DF
