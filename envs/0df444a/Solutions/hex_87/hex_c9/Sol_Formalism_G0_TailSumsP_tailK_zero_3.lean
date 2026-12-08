-- Prove2me | solution 3 for Formalism.G0.TailSumsP.tailK_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:57.279107+00:00
-- url     : https://prove2.me/submissions/50554906-9f5d-4d63-a157-dd86194156fa

import Definitions.hex_ae.hex_57.Def_Formalism_SubspaceCounting_StatementC
import Definitions.hex_00.hex_e4.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TailSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.G0
open Formalism.G0.TailSumsP
theorem solution {K : ℕ} (α : Fin K → ℕ) : tailK α 0 = ∑ l, α l := by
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
  | (try unfold tailK; first | rfl | simp_all | ring | omega | grind | aesop)
