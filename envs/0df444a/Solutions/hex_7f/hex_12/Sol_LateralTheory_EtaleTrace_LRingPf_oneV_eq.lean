-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.oneV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:29:06.036136+00:00
-- url     : https://prove2.me/submissions/6ea02b88-0064-4e6b-b475-4014b6f39730

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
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
theorem _root_.solution (h11 : A11) (X : Scheme.{0}) (hl : IsUnit (l : Γ(X, ⊤))) : oneV l X = (1 : ℚ_[l]) ⊗ₜ z0 l h11 X hl := by
  have hs := pick_spec (P := fun c : V l X 0 => ∀ z : Hl l (sch.obj X) 0 0, (∀ j, z.1 j = one (l ^ j) (sch.obj X)) →
    c = 1 ⊗ₜ z) ⟨(1 : ℚ_[l]) ⊗ₜ z0 l h11 X hl, fun z hz => by
      congr 1; exact Subtype.ext (funext fun j => (hz j).symm)⟩
  exact hs _ (fun j => rfl)
end LateralTheory.EtaleTrace.LRingPf
