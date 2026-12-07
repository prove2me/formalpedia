-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.single_quad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:18.426258+00:00
-- url     : https://prove2.me/submissions/98908030-fa16-4104-9c32-40b7defb8216

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
theorem solution (B : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    star (Pi.single k (1 : ℂ) : Fin N → ℂ) ⬝ᵥ (B *ᵥ Pi.single k 1) = B k k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
