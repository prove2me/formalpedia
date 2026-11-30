-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmtLAF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:44.329064+00:00
-- url     : https://prove2.me/submissions/559017f8-8d46-4754-bb1a-0bdab9adf16f

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_3b.hex_1c.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt1
import Theorems.hex_1a.hex_f6.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
  (ZF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Loc8 (XF x hx i))
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (h : AdmLAF Fm XF ZF) : FamilyConclusionLA Fm XF := by
  obtain ⟨x0, h⟩ := h
  exact ⟨x0, fun x hx h0 i => ⟨stmt1 _ _ _ (h x hx h0 i).1, stmt2 _ _ (h x hx h0 i).2⟩⟩
end Formalism.MainNotions.ThetaNormsAndLinks
