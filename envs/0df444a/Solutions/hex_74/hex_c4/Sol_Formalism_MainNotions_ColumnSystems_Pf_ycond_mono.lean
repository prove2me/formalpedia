-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ycond_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:31:41.284371+00:00
-- url     : https://prove2.me/submissions/451e914d-48eb-480e-9f67-d7ee732d5d90

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Theorems.hex_7b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_of_stable
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_PolBridge_ycond_le
import Theorems.hex_7f.hex_5e.Thm_Formalism_MainNotions_G_PolBridge_ycond_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (j : ℕ) {M M' : WithTop ℤ} (h : M ≤ M') :
    YCond K (r := r) LL j M ≤ YCond K (r := r) LL j M' := by
  refine ycond_of_stable LL j M' _ ?_ (ycond_stable LL j M)
  refine (ycond_le LL j M).trans ?_
  intro x hx
  rw [MvPolynomial.mem_restrictSupport_iff] at hx ⊢
  exact fun m hm => le_trans (hx hm) h
end Formalism.MainNotions.ColumnSystems.Pf
