-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_zero_iff_df68f1f94101
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:31.702177+00:00
-- url     : https://prove2.me/submissions/e767d61c-ad62-4e4b-97e6-c22ded6b5a7b

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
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
    DminN (Y.W τ).z (Y.W τ).z' (Y.γ t τ) D.R.rS = 0 ↔ Dr (X.fl t) (X.fl' t) = 0 := by
  rw [← norm_eq_zero, d_norm_Dmin Y hrd t τ D.R.rS (Nat.le_succ _)]
  unfold absDl absReal
  rw [mul_eq_zero, norm_eq_zero, map_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (Real.rpow_pos_of_pos hrd _).ne'
  · intro h
    exact Or.inl h
end Formalism.MainNotions.BridgeLemma₂
