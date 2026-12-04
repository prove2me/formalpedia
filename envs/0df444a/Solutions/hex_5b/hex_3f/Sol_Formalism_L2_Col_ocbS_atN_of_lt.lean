-- Prove2me | solution 1 for Formalism.L2.Col.ocbS_atN_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:32:54.694972+00:00
-- url     : https://prove2.me/submissions/aaaf08fb-359d-4c93-8963-6d553570c1b1

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {N l : ℕ} (v : Fin N → k) (hl : l < N) : Loc.atN v l = v ⟨l, hl⟩ := by
  unfold Loc.atN
  rw [dif_pos hl]
end Formalism.L2.Col
