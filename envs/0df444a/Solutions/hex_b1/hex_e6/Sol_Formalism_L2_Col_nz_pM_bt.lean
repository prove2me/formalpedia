-- Prove2me | solution 1 for Formalism.L2.Col.nz_pM_bt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:38:09.309922+00:00
-- url     : https://prove2.me/submissions/30a007ef-547a-4a54-bf1e-73b207726c52

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG
import Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (κ : Type) [CommRing κ] {β : ℕ → ℕ} (s : Equiv.Perm (Fin n)) (hβ : ∀ b : Fin n, β (s b).val = β b.val) :
    permGL κ s ∈ btG n κ β := by
  rw [mem_btG]
  intro i j hij
  rw [permGL_val, pM_apply, if_neg]
  intro h
  rw [h, hβ] at hij
  exact lt_irrefl _ hij
end Formalism.L2.Col
