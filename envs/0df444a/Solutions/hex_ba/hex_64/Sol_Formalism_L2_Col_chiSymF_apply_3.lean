-- Prove2me | solution 3 for Formalism.L2.Col.chiSymF_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:32.187941+00:00
-- url     : https://prove2.me/submissions/bf870486-5c62-4130-8778-79b857894b74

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
variable (κ)
variable {κ}
variable {K : Type} [Field K]
theorem solution (ψ : AddChar κ K) (n k rS : ℕ) (M : ↥(HPsymF κ n k rS)) :
    chiSymF ψ n k rS M = chiSym ψ n k rS ⟨toSymOrd κ n k rS M.1, M.2⟩ := by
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
  | (try unfold chiSymF; try unfold chiSym; try unfold toSymOrd; first | rfl | simp_all | ring | omega | grind | aesop)
