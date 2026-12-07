-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LVs.TC.smul_conjCm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:11.906872+00:00
-- url     : https://prove2.me/submissions/9d63623e-7c15-4810-bed3-6393e9fb42db

import Mathlib
import Definitions.hex_ac.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCMatC
import Definitions.hex_77.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_StarExpNegI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.TC
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
theorem solution (c : ℂ) (X : M2 n) : c • (Cm n * X * CmI n) = Cm n * (c • X) * CmI n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
