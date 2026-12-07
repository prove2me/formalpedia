-- Prove2me | solution 2 for Formalism.L2.Col.rlc_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:40:52.184391+00:00
-- url     : https://prove2.me/submissions/f33596a2-2b3a-463b-9d89-73fddc5be823

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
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
theorem solution (L M : Submodule (𝓞 E) (Fin n → E)) :
    L.toAddSubgroup.relIndex M.toAddSubgroup = Nat.card (M ⧸ L.submoduleOf M) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
