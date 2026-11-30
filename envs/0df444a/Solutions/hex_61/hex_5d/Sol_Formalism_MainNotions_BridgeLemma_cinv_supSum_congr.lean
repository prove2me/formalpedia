-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cinv_supSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:40.79713+00:00
-- url     : https://prove2.me/submissions/b191ffbf-c047-4404-a6a2-adbd8cafccdf

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) K}
    (h : ∀ (a : Fin n) (h : a.val + 1 < n), B a ⟨a.val + 1, h⟩ = A a ⟨a.val + 1, h⟩) : supSum B = supSum A := by
  unfold supSum
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with h1
  · exact h a h1
  · rfl
end Formalism.MainNotions.BridgeLemma
