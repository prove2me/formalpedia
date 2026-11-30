-- Prove2me | solution 1 for Formalism.L2.Col.glm_InJ_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:10:50.261186+00:00
-- url     : https://prove2.me/submissions/99f0cca7-d478-4624-b109-1ce62856b84d

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Theorems.hex_88.hex_f3.Thm_Formalism_L2_Col_glm_mem_uniUT
import Theorems.hex_bf.hex_85.Thm_Formalism_L2_Col_glm_mem_fixCol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
variable {κ k' : Type} [CommRing κ] [Field k'] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a t j : ℕ} (ht : 0 < t) (hn : n ≤ a + j * t + 1) (fc : ℕ) (M : GL (Fin n) κ) :
    glmInJ a t fc false (M : Matrix (Fin n) (Fin n) κ) ↔ M ∈ uniUT n κ a (List.replicate j t) ⊓ fixCol n κ fc := by
  rw [Subgroup.mem_inf, glm_mem_uniUT ht hn, glm_mem_fixCol]
  unfold glmInJ
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3, fun h => by cases h⟩
end Formalism.L2.Col
