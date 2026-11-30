-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_Kt_pos_3fe2cb63685f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:50.779814+00:00
-- url     : https://prove2.me/submissions/5ea58c0a-49e4-4fa3-a923-130ca57ba7dd

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_f2.hex_cf.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_chRatio_pos_56d2bc0edd58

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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) :
    0 < rows_Kt Y t := by
  unfold rows_Kt
  exact Finset.prod_pos (fun τ _ => rowsT_chRatio_pos Y hrd t hG hrel τ)
end Formalism.MainNotions.BridgeLemma₂
