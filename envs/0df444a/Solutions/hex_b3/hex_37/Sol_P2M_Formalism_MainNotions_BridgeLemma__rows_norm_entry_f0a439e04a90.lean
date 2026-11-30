-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_norm_entry_f0a439e04a90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:04:21.229684+00:00
-- url     : https://prove2.me/submissions/9e05c7e8-0c23-4de3-9943-c735418025d5

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Theorems.hex_f4.hex_e3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rhoF_pos_ae2191b27c4a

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
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (Z : GramM D) (i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1))
    (τ : D.what₂.Tau) : ‖gramEntryFunction D Z i τ‖ = ‖embS D τ (Z i.1 i.2)‖ * (rhoF D i.1 * rhoF D i.2) := by
  unfold gramEntryFunction
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (rows_rhoF_pos hrd _) (rows_rhoF_pos hrd _)), mul_comm]
end Formalism.MainNotions.BridgeLemma₂
