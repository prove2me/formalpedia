-- Prove2me | solution 2 for Formalism.L2.Col.insGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:34:09.742701+00:00
-- url     : https://prove2.me/submissions/c9c0a760-b993-4f11-9a04-111a24525bc2

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_b2.hex_3a.Def_Formalism_LocalToGlobal_Columns_LevGSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.Col
variable (κ : Type) [CommRing κ]
variable {κ}
theorem solution (N c k N' : ℕ) (hk : k ≤ N) (hN : N' = N + c) (A : GL (Fin N) κ) (a b : Fin N') :
    ((insGL κ N c k N' hk hN A : GL (Fin N') κ) : Matrix (Fin N') (Fin N') κ) a b =
      Matrix.fromBlocks (A : Matrix (Fin N) (Fin N) κ) 0 0 1 (insEquiv N c k N' hk hN a) (insEquiv N c k N' hk hN b) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold insEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
