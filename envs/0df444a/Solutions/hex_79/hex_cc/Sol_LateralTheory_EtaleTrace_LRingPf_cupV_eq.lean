-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.cupV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:38.927898+00:00
-- url     : https://prove2.me/submissions/bc9fa37e-18f9-4e6f-a88d-211653a7e8a7

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_16.hex_a0.Thm_LateralTheory_EtaleTrace_LRingPf_ext2
import Theorems.hex_7b.hex_9d.Thm_LateralTheory_EtaleTrace_LRingPf_cupQ_tmul
import Theorems.hex_67.hex_2b.Thm_LateralTheory_EtaleTrace_LRingPf_isCup_cupQ
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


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
theorem _root_.solution (h11 : A11) (X : Scheme.{0}) {n m r : ℤ} (h : n + m = r) : cupV l X h = cupQ l h11 X h := by
  have hs : IsCup l X h (cupV l X h) := pick_spec ⟨_, isCup_cupQ l h11 X h⟩
  apply ext2
  intro x y
  rw [hs x y (cupL l (sch.obj X) h h11 x y) (fun j => rfl), cupQ_tmul]
end LateralTheory.EtaleTrace.LRingPf
