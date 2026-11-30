-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.RootedChain.trace_meanVisits
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:19:36.123204+00:00
-- url     : https://prove2.me/submissions/f5689c6c-6be8-407e-984f-7047bb775fcc

import Theorems.hex_4d.hex_90.Thm_MarkovScattering_FiniteReturn_meanVisits_eq
import Definitions.hex_3f.hex_81.Def_MarkovScattering_ExcursionWindow
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)
variable (B : Finset Ω)

theorem solution (hr : M.root ∈ B) :
    meanVisits (M.traceKernel B) ⟨M.root, hr⟩ Finset.univ = (∑ b ∈ B, M.mass b) / M.mass M.root := by
  let T := M.trace B hr
  have eq := meanVisits_eq T.root T.mass T.nonneg T.rowSum (fun x => (T.positive x).le)
    (T.positive T.root) T.stationary T.toRoot Finset.univ
  simpa only [T, trace, Finset.sum_subtype B (fun _ => Iff.rfl)] using eq
