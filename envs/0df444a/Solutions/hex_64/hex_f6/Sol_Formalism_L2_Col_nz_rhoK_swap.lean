-- Prove2me | solution 1 for Formalism.L2.Col.nz_rhoK_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:59:10.679161+00:00
-- url     : https://prove2.me/submissions/b1fd7370-00a4-45b6-a80a-013d3996d6e4

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_c2.hex_71.Thm_Formalism_L2_Col_nz_rhoK_swap_lt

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
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) {a b : Fin n} (hab : a ≠ b) (h : ∀ τ, (lam τ).w a = (lam τ).w b)
    (he : Even (∑ τ, (lam τ).w a)) :
    rhoK lam (fun _ => permGL K (Equiv.swap a b)) (nzExt K lam) = nzExt K lam := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have he' : Even (∑ τ, (lam τ).w b) := by
      rw [← Finset.sum_congr rfl fun τ _ => h τ]
      exact he
    rw [nz_rhoK_swap_lt K lam hlt h, he'.neg_one_zpow, one_smul]
  · rw [Equiv.swap_comm, nz_rhoK_swap_lt K lam hlt (fun τ => (h τ).symm), he.neg_one_zpow, one_smul]
end Formalism.L2.Col
