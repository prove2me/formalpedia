-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.cupQ_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:13.033316+00:00
-- url     : https://prove2.me/submissions/9254583c-ba96-46c8-94a2-e069d2ae2c20

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_dc.hex_9b.Thm_LateralTheory_EtaleTrace_LRingPf_bc_tmul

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
theorem _root_.solution (h11 : A11) (X : Scheme.{0}) {n m r : ℤ} (h : n + m = r) (x : Hl l (sch.obj X) n 0) (y : Hl l (sch.obj X) m 0) :
    cupQ l h11 X h ((1 : ℚ_[l]) ⊗ₜ x) ((1 : ℚ_[l]) ⊗ₜ y) = (1 : ℚ_[l]) ⊗ₜ cupL l (sch.obj X) h h11 x y := by
  rw [cupQ, bc_tmul, mul_one]
end LateralTheory.EtaleTrace.LRingPf
