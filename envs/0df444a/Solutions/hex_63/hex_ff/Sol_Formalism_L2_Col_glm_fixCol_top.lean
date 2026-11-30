-- Prove2me | solution 1 for Formalism.L2.Col.glm_fixCol_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:00:30.906452+00:00
-- url     : https://prove2.me/submissions/8b7dbf19-4cb7-4a68-8ded-b99ac325de1a

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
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
theorem _root_.solution {c : ℕ} (hc : n ≤ c) : fixCol n κ c = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [glm_mem_fixCol]
  intro x y hy
  exfalso
  have := y.isLt
  omega
end Formalism.L2.Col
