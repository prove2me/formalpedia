-- Prove2me | solution 1 for LateralTheory.DivDb.ChainPf.ev_bind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:55:24.719559+00:00
-- url     : https://prove2.me/submissions/e1fa94b2-d7a6-4838-aa0b-f0458c6220a7

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Theorems.hex_0b.hex_3a.Thm_LateralTheory_DivDb_ChainPf_ev_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ChainPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N M : ℕ}
namespace LateralTheory.DivDb.ChainPf
theorem _root_.solution (φ : Mat C N →ₗ[C] Mat C M) (x : Mat C N) (f : MP C M) :
    ev x (bind₁ (lin φ) f) = ev (φ x) f := by
  show eval₂Hom (RingHom.id C) _ (bind₁ (lin φ) f) = eval₂Hom (RingHom.id C) _ f
  rw [eval₂Hom_bind₁]
  congr 2; funext q; exact ev_lin φ x q
end LateralTheory.DivDb.ChainPf
