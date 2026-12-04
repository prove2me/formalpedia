-- Prove2me | solution 1 for Formalism.L2.Col.colBase_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:59:51.079147+00:00
-- url     : https://prove2.me/submissions/a867fbe6-4c74-48db-baba-38740d8ceff2

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_aa.hex_87.Thm_Formalism_L2_Col_rlc_span_dualSet
import Theorems.hex_7e.hex_f8.Thm_Formalism_L2_Col_rlc_relIndex
import Theorems.hex_79.hex_52.Thm_Formalism_L2_Col_card_Lsh_quot_L_of_ok
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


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
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (n : ℕ) [NeZero n]
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) :
    (baseLb X.E n (Pr.vT u)).toAddSubgroup.relIndex
      (Submodule.span (𝓞 X.E) (Formalism.BasicNotions.dualSet (hc.sig : X.E →+* X.E) (1 : Matrix (Fin n) (Fin n) X.E)
        (baseLb X.E n (Pr.vT u)))).toAddSubgroup = Pr.T u ^ (2 * X.f) := by
  rw [rlc_span_dualSet, rlc_relIndex]
  exact card_Lsh_quot_L_of_ok hPr u (DecoSet.base X.E n (Pr.vT u) Pr.vGs)
end Formalism.L2.Col
