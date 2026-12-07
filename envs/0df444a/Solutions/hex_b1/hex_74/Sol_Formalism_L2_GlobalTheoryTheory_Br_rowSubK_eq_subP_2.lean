-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.rowSubK_eq_subP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:21:22.726421+00:00
-- url     : https://prove2.me/submissions/10f8f8d9-c0d6-47a3-8b4d-00184de7b66c

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem solution (o : ι → Matrix (Fin n) (Fin n) ℂ) : rowSubK o = subP o := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | (ext; simp) | simp | simp_all | ring | omega | tauto
