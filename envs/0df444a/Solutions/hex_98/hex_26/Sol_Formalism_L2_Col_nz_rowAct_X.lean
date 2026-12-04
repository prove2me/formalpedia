-- Prove2me | solution 1 for Formalism.L2.Col.nz_rowAct_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:44.511049+00:00
-- url     : https://prove2.me/submissions/b2817c5f-f4a1-4e22-82f6-b11df64b1454

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (s : Equiv.Perm (Fin n)) (v : Fin n × Fin n) :
    rowAct K (n := n) (pM K s)ᵀ (X v) = X (s v.1, v.2) := by
  unfold rowAct
  rw [aeval_X, Finset.sum_eq_single (s v.1)]
  · rw [Matrix.transpose_apply, pM_apply, if_pos rfl, C_1, one_mul]
  · intro b _ hb
    rw [Matrix.transpose_apply, pM_apply, if_neg hb, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.L2.Col
