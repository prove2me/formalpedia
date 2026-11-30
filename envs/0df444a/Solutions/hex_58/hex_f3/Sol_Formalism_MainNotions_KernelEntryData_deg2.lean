-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.deg2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:52.4565+00:00
-- url     : https://prove2.me/submissions/d620211c-0602-4361-879f-b9859fbe70b6

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {p : ℕ} {Kc : Type} [Field Kc] {Oc : Subring Kc}
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution (n : Fin 2 →₀ ℕ) : n.degree = n 0 + n 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
end Formalism.MainNotions.KernelEntryData
