-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.isCup_cupQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:49.114443+00:00
-- url     : https://prove2.me/submissions/f13d7663-5ef8-4ceb-bc39-c4e9632fe366

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_7b.hex_9d.Thm_LateralTheory_EtaleTrace_LRingPf_cupQ_tmul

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
variable (l : ℕ) [Fact l.Prime]
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution (h11 : A11) (X : Scheme.{0}) {n m r : ℤ} (h : n + m = r) : IsCup l X h (cupQ l h11 X h) := by
  intro x y z hz
  rw [cupQ_tmul]
  congr 1
  exact Subtype.ext (funext fun j => (hz j).symm)
end LateralTheory.EtaleTrace.LRingPf
