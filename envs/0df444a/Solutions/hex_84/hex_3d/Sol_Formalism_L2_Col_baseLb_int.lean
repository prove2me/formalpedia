-- Prove2me | solution 1 for Formalism.L2.Col.baseLb_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:23.860672+00:00
-- url     : https://prove2.me/submissions/092abc6f-3d93-4b0b-a493-7c3eb81621f3

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_46.hex_80.Thm_Formalism_L2_Col_rlc_dualSet
import Theorems.hex_71.hex_81.Thm_Formalism_L2_Col_Deco_Ok_L_le_Lsh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution : ∀ x ∈ baseLb E n ST,
    x ∈ Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST) := by
  intro x hx
  rw [rlc_dualSet]
  exact (Deco.base_ok (E := E) (n := n) (ST := ST) (SG := ∅)).L_le_Lsh hx
end Formalism.L2.Col
