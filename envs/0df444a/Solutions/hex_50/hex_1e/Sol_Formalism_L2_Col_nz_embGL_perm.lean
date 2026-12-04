-- Prove2me | solution 1 for Formalism.L2.Col.nz_embGL_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:58.179183+00:00
-- url     : https://prove2.me/submissions/6c73c267-1d8d-4e30-8ca3-46d0e5edcf6a

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0e.hex_53.Thm_Formalism_L2_Col_pM_map
import Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val
import Theorems.hex_9e.hex_ed.Thm_Formalism_L2_DIV_embGL_coe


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
variable {E : Type} [Field E] (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K)
namespace Formalism.L2.Col
theorem _root_.solution (s : Equiv.Perm (Fin n)) : embGL emb (permGL E s) = fun _ => permGL K s := by
  funext τ
  apply Units.ext
  rw [embGL_coe, permGL_val, permGL_val, pM_map]
end Formalism.L2.Col
