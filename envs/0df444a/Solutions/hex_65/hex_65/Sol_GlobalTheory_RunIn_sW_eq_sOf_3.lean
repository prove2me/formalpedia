-- Prove2me | solution 3 for GlobalTheory.RunIn.sW_eq_sOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:43.723848+00:00
-- url     : https://prove2.me/submissions/3c03432a-186b-4362-833d-0a8258f5287d

import Mathlib
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
variable {D : D7}
theorem solution (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ) {j : ℕ}
    (ka wL wF : WeightFamilies.Wt D j) (T : ℕ) : (scalOfP B hinj EX p ka wL wF T).sW = sOf B hinj EX wL := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scalOfP; try unfold sOf; first | rfl | omega | ring | norm_num | simp_all | grind)
