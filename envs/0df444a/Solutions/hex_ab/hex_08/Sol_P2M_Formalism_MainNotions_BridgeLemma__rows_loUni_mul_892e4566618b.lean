-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_loUni_mul_892e4566618b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:08:25.334455+00:00
-- url     : https://prove2.me/submissions/7703bef7-23ce-4f9a-a869-7878be99a541

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [CommRing K] {N : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {L M : Matrix (Fin N) (Fin N) K} (hL : IsLoUni L) (hM : IsLoUni M) : IsLoUni (L * M) := by
  intro i j
  constructor
  · intro hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge i k with hik | hki
    · rw [(hL i k).1 hik, zero_mul]
    · rw [(hM k j).1 (lt_of_le_of_lt hki hij), mul_zero]
  · intro hij
    subst hij
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [(hL i i).2 rfl, (hM i i).2 rfl, one_mul]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · rw [(hM k i).1 h, mul_zero]
      · rw [(hL i k).1 h, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
end Formalism.MainNotions.BridgeLemma₂
