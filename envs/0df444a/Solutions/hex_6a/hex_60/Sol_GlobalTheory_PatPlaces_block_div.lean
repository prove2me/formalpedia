-- Prove2me | solution 1 for GlobalTheory.PatPlaces.block_div
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T17:36:26.873147+00:00
-- url     : https://prove2.me/submissions/ef3d31f8-6417-46e7-9659-3a4b4ae0bdf9

import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedLevelPatternToFramePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory GlobalTheory.PatPlaces
theorem solution {r τ i u : ℕ} (hu : u < τ) : (r + i * τ + u - r) / τ = i := by
  have hτ : 0 < τ := by omega
  rw [show r + i * τ + u - r = u + τ * i by rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ hτ,
    Nat.div_eq_of_lt hu, zero_add]
