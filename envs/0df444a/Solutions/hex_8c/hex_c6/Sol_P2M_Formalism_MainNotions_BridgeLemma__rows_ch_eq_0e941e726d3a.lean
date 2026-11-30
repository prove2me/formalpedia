-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_ch_eq_0e941e726d3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:31.645915+00:00
-- url     : https://prove2.me/submissions/0da0687c-0d5c-454f-8f3a-bf13872e686e

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_c6.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_frameExp_succ_75f90120efdc
import Theorems.hex_53.hex_73.Thm_Formalism_MainNotions_BridgeLemma_d_norm_Dmin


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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (τ : D.what₂.Tau) :
    chV (Tr D u) (Tr D u') (Y.W τ).z (Y.W τ).z' (Y.γ t τ) =
      Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by
  have h1 := d_norm_Dmin Y hrd t τ (D.R.rS + 1) le_rfl
  have h2 := d_norm_Dmin Y hrd t τ D.R.rS (Nat.le_succ _)
  unfold DminN at h1 h2
  rw [dif_pos (by omega)] at h1 h2
  have h1' : ‖Formalism.QuantumDeterminants.Dmin D.R.k D.R.rS (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Fin.last (D.R.rS + 1))‖ =
      absDl D (ZhatL (X.fl t) (X.fl' t)) (D.R.rS + 1) τ := h1
  unfold chV Lat.ch Formalism.QuantumDeterminants.zeta
  rw [norm_div, map_div₀, norm_div, h1', h2]
  unfold absDl absReal
  rw [rows_frameExp_succ, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hrd _).ne']
  rfl
end Formalism.MainNotions.BridgeLemma₂
