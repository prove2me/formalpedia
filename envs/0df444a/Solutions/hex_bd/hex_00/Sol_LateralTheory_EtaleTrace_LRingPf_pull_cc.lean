-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.pull_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:24.47568+00:00
-- url     : https://prove2.me/submissions/030d1faa-f9f7-41a1-8d91-5b406f59fd4e

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_d3.hex_25.Thm_LateralTheory_EtaleTrace_LRingPf_pull_cast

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
theorem _root_.solution (h6 : DivisorNaturality) [NeZero q] (f : E ⟶ E') (a : Ht q E' n 0) (b : Ht q E' m 0) :
    pull _ f _ _ (Ht.cast h (add_zero 0) (cup q a b)) = Ht.cast h (add_zero 0) (cup q (pull _ f _ _ a) (pull _ f _ _ b)) := by
  rw [pull_cast, (h6 q).1 f a b]
end LateralTheory.EtaleTrace.LRingPf
