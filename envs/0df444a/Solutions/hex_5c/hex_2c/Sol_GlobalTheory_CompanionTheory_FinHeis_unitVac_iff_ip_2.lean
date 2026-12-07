-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FinHeis.unitVac_iff_ip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:23.282911+00:00
-- url     : https://prove2.me/submissions/8d33aaec-4c7b-4760-8336-433144bdf4f9

import Mathlib
import Definitions.hex_ce.hex_81.Def_Development_AutomorphicSpectrum_Definitions_MembershipCriteria_LaEqSqrtSmulLam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinHeis
variable {X M : Type} [AddCommGroup X] [AddCommGroup M] [Module ℂ M] (S : Sys X M)
theorem solution (al : X → ℂ) (Γ : AddSubgroup X) (φ : M) :
    UnitVac S al Γ φ ↔ Law S al Γ φ ∧ ip S φ φ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
