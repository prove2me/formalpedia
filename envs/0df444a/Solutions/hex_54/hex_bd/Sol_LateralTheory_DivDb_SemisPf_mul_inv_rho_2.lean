-- Prove2me | solution 2 for LateralTheory.DivDb.SemisPf.mul_inv_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:13.195743+00:00
-- url     : https://prove2.me/submissions/e5a79607-5fa1-43b9-8c7e-118ae23f6373

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SemisPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
theorem solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin N) C) (g : Γ) :
    (ρ g : Mat C N) * (ρ g⁻¹ : Mat C N) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
