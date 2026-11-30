-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.natPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:22.956382+00:00
-- url     : https://prove2.me/submissions/e67eb4a0-b061-40fe-9d17-92ea24bd8fbd

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_c5.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LogLeOfLeSq
import Theorems.hex_26.hex_a3.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_next
import Theorems.hex_a1.hex_5b.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_tops


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (f : Fin n' → ℕ) :
    ∏ s ∈ TT, f s = ∏ j, (f (segNext TT j) * ∏ i, f (segPos TT j i)) := by
  have h := prod_tops TT h2 (fun s => (f s : ℝ))
  rw [Finset.prod_mul_distrib, ← prod_next TT (fun s => (f s : ℝ)), ← Finset.prod_mul_distrib] at h
  exact_mod_cast h
end Formalism.MainNotions.ColumnSystems.Pf
