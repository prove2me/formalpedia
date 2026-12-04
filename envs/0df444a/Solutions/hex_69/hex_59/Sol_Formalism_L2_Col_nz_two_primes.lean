-- Prove2me | solution 1 for Formalism.L2.Col.nz_two_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:44:22.286733+00:00
-- url     : https://prove2.me/submissions/0910f089-a988-4669-a2e7-56e696ee352b

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos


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
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) : ∃ w1 ∈ Pr.vG 0, ∃ w2 ∈ Pr.vG 1, w2 ≠ w1 := by
  have hc : ∀ i, (Pr.vG i).Nonempty := fun i => by
    rw [← Finset.card_pos, hPr.vG_card]
    exact hX.f_pos
  obtain ⟨w1, h1⟩ := hc 0
  obtain ⟨w2, h2⟩ := hc 1
  refine ⟨w1, h1, w2, h2, fun h => hPr.g_ne ?_⟩
  rw [← hPr.vG_norm 0 w1 h1, ← hPr.vG_norm 1 w2 h2, h]
end Formalism.L2.Col
