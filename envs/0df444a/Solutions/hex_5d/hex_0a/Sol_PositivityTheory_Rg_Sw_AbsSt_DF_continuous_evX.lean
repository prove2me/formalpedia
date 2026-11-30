-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.DF.continuous_evX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:56:53.146186+00:00
-- url     : https://prove2.me/submissions/fcbe2737-4202-4671-a81f-92ea85cd8a78

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
import Definitions.hex_5e.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestExtra
import Definitions.hex_49.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousEvX
import Theorems.hex_98.hex_47.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_continuous_ept
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
theorem _root_.solution (P : PX m n) : Continuous fun x : Fin m → Fin n → ℂ => evX P x :=
  (MvPolynomial.continuous_eval P).comp continuous_ept
end PositivityTheory.Rg.Sw.AbsSt.DF
