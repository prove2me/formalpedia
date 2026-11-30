-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Yzb2_aux3__89441f3252cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:44.225892+00:00
-- url     : https://prove2.me/submissions/20f304d0-5bad-4e75-a083-1a77c9702f50

import Mathlib
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yzb2.aux3
theorem _root_.solution.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) (r : R) {x : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → r • x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by
  rintro R _ W _ _ S L r x ⟨s, hs, hx⟩
  refine ⟨s, hs, ?_⟩
  rw [smul_comm]
  exact L.smul_mem _ hx
end UpperTheory.Reformulated.B.Yzb2.aux3
