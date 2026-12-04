-- Prove2me | solution 1 for Formalism.L2.Host.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:21:29.144637+00:00
-- url     : https://prove2.me/submissions/bbe02ce5-880d-439e-8fa2-526ad09206a9

import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.Host
theorem _root_.solution (H : Formalism.BasicNotions.Host D.R) (z : H.E) : H.conj (H.conj z) = z := by
  obtain ⟨T⟩ := Frame.exists H
  apply (T.ι.injective.comp T.j.injective)
  show T.ι (T.j (H.conj (H.conj z))) = T.ι (T.j z)
  rw [T.conj, T.conj, Complex.conj_conj]
end Formalism.L2.Host
