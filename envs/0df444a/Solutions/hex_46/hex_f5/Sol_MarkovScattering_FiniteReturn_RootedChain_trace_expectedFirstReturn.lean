-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.RootedChain.trace_expectedFirstReturn
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:18:37.262154+00:00
-- url     : https://prove2.me/submissions/8bd9b36e-be46-4d30-a03c-6277d50fe488

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel
import Theorems.hex_ae.hex_44.Thm_MarkovScattering_FiniteReturn_RootedChain_expectedFirstReturn_eq

/-! The positive-time first-return distribution and its first moment, on a chain
and on its true first-hit trace. -/

namespace MarkovScattering.FiniteReturn

open Filter Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

namespace RootedChain

variable (M : RootedChain Ω)

end RootedChain
end
end MarkovScattering.FiniteReturn

set_option autoImplicit false

open MarkovScattering
open MarkovScattering.FiniteReturn
open Filter Topology
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)
theorem solution (B : Finset Ω) (hr : M.root ∈ B) :
    expectedFirstReturn (M.traceKernel B) ⟨M.root, hr⟩ = (∑ x ∈ B, M.mass x) / M.mass M.root := by
  simpa only [trace, Finset.sum_subtype B (fun _ => Iff.rfl)] using
    (M.trace B hr).expectedFirstReturn_eq
