-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Yzb1_aux3__0316d1b79841
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:37.874243+00:00
-- url     : https://prove2.me/submissions/87218d32-6d65-44f9-92e3-52678cdf20d6

import Mathlib
import Definitions.hex_ec.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocLenEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yzb1.aux3
theorem _root_.solution.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) (r : R) {x : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → r • x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by
  rintro R _ W _ _ S L r x ⟨s, hs, hx⟩
  refine ⟨s, hs, ?_⟩
  rw [smul_comm]
  exact L.smul_mem r hx
end UpperTheory.Reformulated.B.Yzb1.aux3
