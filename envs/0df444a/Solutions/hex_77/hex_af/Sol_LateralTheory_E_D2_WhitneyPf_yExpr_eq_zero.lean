-- Prove2me | solution 1 for LateralTheory.E.D2.WhitneyPf.yExpr_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:50.229134+00:00
-- url     : https://prove2.me/submissions/0b70279e-1795-4df2-ac11-c8d26591a6d4

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
import Theorems.hex_87.hex_84.Thm_P2M_LateralTheory_E_D2_WhitneyPf___yExpr_74ce24d35022

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}
variable [NeZero q]
namespace LateralTheory.E.D2.WhitneyPf
theorem _root_.solution (P : Collected q) {E : Spc} (h : Inv q E) {a : ℕ} (V : E ⟶ ofCat (glCat a))
    (c : ∀ j : ℕ, Ht q E (2 * j) j) (hc : IsChern P h V c) : yExpr (PB.pr V) (PB.line V) c a = 0 := by
  have := ι_yExpr P h (inv_of (PB.pr V) h) (PB.pr V) (PB.line V) c a
  rw [hc.2.2] at this
  rw [← P.π_ι (inv_of (PB.pr V) h) a (yExpr (PB.pr V) (PB.line V) c a), this, map_zero]
end LateralTheory.E.D2.WhitneyPf
