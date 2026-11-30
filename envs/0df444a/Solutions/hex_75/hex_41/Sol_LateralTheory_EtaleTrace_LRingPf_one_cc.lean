-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.one_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:23.281342+00:00
-- url     : https://prove2.me/submissions/02e08c62-8e04-4702-aee3-ef5c55c882f1

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_10.hex_72.Thm_LateralTheory_EtaleTrace_LRingPf_cast_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {q : ℕ} {E E' : Spc} {n m r : ℤ} (h : n + m = r)
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution (h6 : DivisorRingCompatibility) [NeZero q] (hi : GlobalTheory.EtC.Inv q E) (a : Ht q E n 0) :
    Ht.cast (zero_add n) (add_zero 0) (cup q (one q E) a) = a := by
  rw [(h6 q E).1 hi a, cast_cast]; rfl
end LateralTheory.EtaleTrace.LRingPf
