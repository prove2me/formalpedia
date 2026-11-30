-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:54:04.124305+00:00
-- url     : https://prove2.me/submissions/35b9cc28-8099-4026-a938-e7d145c51581

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_8c.hex_c6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_ch_eq_0e941e726d3a
import Theorems.hex_6b.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_zero_iff_df68f1f94101
import Theorems.hex_bd.hex_37.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Tr_pos_dfd416b7dd2a
import Theorems.hex_59.hex_a4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_sq_aee0d3a7c282
import Theorems.hex_18.hex_da.Thm_Formalism_MainNotions_BridgeLemma_d_Gf_eq
import Theorems.hex_53.hex_73.Thm_Formalism_MainNotions_BridgeLemma_d_norm_Dmin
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
    nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ) =
      Tr D u' * Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 := by
  have hc := rowsT_ch_sq Y hrd t hG hrel hD τ
  have e : Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 =
      Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 - 1 := by linarith
  rw [e, ← rows_ch_eq Y hrd t τ]
  have h1 := d_norm_Dmin Y hrd t τ (D.R.rS + 1) le_rfl
  have h2 := d_norm_Dmin Y hrd t τ D.R.rS (Nat.le_succ _)
  have hD' : 0 < absDl D (termGramMatrix X t) D.R.rS τ := by
    rw [← h2]; exact norm_pos_iff.2 fun h => hD ((rows_Dr_zero_iff Y hrd t τ).1 h)
  unfold nuV
  rw [h2, d_Gf_eq Y hrd t τ]
  unfold DminN at h1 h2
  rw [dif_pos (by omega)] at h1 h2
  have h1' : ‖Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Fin.last (D.R.rS + 1))‖ =
      absDl D (ZhatL (X.fl t) (X.fl' t)) (D.R.rS + 1) τ := h1
  have hT := rowsT_Tr_pos D u
  have hT' := rowsT_Tr_pos D u'
  unfold chV Formalism.QuantumDeterminants.zeta Gz
  rw [norm_div, h1', h2, div_pow, div_pow, Real.sq_sqrt (mul_pos hT hT').le]
  have e1 : ((Tu D u : ℕ) : ℝ) = Tr D u := rfl
  have e2 : ((Tu D u' : ℕ) : ℝ) = Tr D u' := rfl
  rw [e1, e2]
  have hy : absDl D (ZhatL (X.fl t) (X.fl' t)) D.R.rS τ ≠ 0 := hD'.ne'
  field_simp
end Formalism.MainNotions.BridgeLemma₂
