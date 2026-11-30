-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_sq_aee0d3a7c282
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:45:15.732183+00:00
-- url     : https://prove2.me/submissions/b56ede1f-54a3-4c2d-826c-1e7a6c1f33fe

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_44.hex_01.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open NumberField
variable {D : D7}
variable {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (hD : Dr (X.fl t) (X.fl' t) ≠ 0) (τ : D.what₂.Tau) :
    Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 =
      Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 + 1 := by
  have hsh := rowsT_sh_pos Y hrd t hG hrel hD τ
  unfold Lat.sh at hsh ⊢
  have hx : 0 < Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 - 1 := Real.sqrt_pos.mp hsh
  rw [Real.sq_sqrt hx.le]
  ring
end Formalism.MainNotions.BridgeLemma₂
