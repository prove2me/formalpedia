-- Prove2me | solution 1 for Formalism.L2.Col.sl_ocbM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:57:41.754549+00:00
-- url     : https://prove2.me/submissions/205f1168-02db-4dbb-9bda-c468cd0454d4

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt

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
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} (M : GL (Fin N) κ) (p p' : Fin N) : ocbM M p.val p'.val = (M : Matrix (Fin N) (Fin N) κ) p p' := by
  unfold ocbM
  rw [dif_pos ⟨p.2, p'.2⟩]
end Formalism.L2.Col
