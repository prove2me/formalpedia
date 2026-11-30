-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.log_prod_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:02.874972+00:00
-- url     : https://prove2.me/submissions/dc50b3b0-ecaf-4a15-9026-9546df781d9a

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {S : Type} (T : Finset S) (x : S → ℝ) (hx : ∀ s, 0 < x s) (a : S → ℤ) :
    Real.log (∏ s ∈ T, x s ^ a s) = ∑ s ∈ T, (a s : ℝ) * Real.log (x s) := by
  rw [Real.log_prod (fun s _ => (zpow_pos (hx s) _).ne')]
  exact Finset.sum_congr rfl fun s _ => by rw [Real.log_zpow]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
