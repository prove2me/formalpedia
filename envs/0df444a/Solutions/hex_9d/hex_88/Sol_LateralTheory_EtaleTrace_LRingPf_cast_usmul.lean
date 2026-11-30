-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.cast_usmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:28:19.731641+00:00
-- url     : https://prove2.me/submissions/5a452257-5053-4642-a921-159be584d17b

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf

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
variable {q : ℕ} {E : Spc}
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (k : ℤˣ) (x : Ht q E n i) :
    Ht.cast h1 h2 (k • x) = k • Ht.cast h1 h2 x := by
  subst h1 h2; rfl
end LateralTheory.EtaleTrace.LRingPf
