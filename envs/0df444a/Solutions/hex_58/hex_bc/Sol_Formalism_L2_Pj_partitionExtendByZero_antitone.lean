-- Prove2me | solution 1 for Formalism.L2.Pj.partitionExtendByZero_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:41:39.751634+00:00
-- url     : https://prove2.me/submissions/70e84d4b-8ba4-48e4-ba58-ca4156341ae1

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {p : ℕ} {f : Fin p → ℕ} (hf : Antitone f) : Antitone (ext0 f) := by
  intro i k hik
  unfold ext0
  by_cases hk : k < p
  · rw [dif_pos hk, dif_pos (lt_of_le_of_lt hik hk)]; exact hf hik
  · rw [dif_neg hk]; exact Nat.zero_le _
end Formalism.L2.Pj
