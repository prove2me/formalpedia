-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:22:07.619775+00:00
-- url     : https://prove2.me/submissions/30fdc1ad-d28a-4449-b386-841fe353038c

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_ad.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4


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
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') : rows_Kt Y t = rows_KZ D u u' (termGramMatrix X t) := by
  unfold rows_Kt rows_KZ
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [rows_chRatio_eq Y hrd t τ]
  unfold onePlusChSh
  by_cases h0 : Dr (X.fl t) (X.fl' t) = 0
  · have h0' : leadMinorE (termGramMatrix X t) D.R.rS = 0 := h0
    rw [if_pos h0, if_pos h0']
  · have h0' : ¬ leadMinorE (termGramMatrix X t) D.R.rS = 0 := h0
    rw [if_neg h0, if_neg h0']
    rfl
end Formalism.MainNotions.BridgeLemma₂
