-- Prove2me | solution 2 for Formalism.L2.Col.glm_mem_fixCol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:18:16.151755+00:00
-- url     : https://prove2.me/submissions/b7fa810a-89b4-47ec-896b-7a5ccdfb9fa6

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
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
theorem solution (c : ℕ) (M : GL (Fin n) κ) :
    M ∈ fixCol n κ c ↔ ∀ x y : Fin n, (y : ℕ) = c → (M : Matrix (Fin n) (Fin n) κ) x y = if x = y then 1 else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
