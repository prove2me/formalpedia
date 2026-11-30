-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_DeD_nonneg_eb62816761bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:03.751138+00:00
-- url     : https://prove2.me/submissions/d168eaaa-e7a4-4eb4-a4ad-d5c54560348f

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_88.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_pos_b2752b05754a
import Theorems.hex_89.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Tr_pos_700e6f87998a
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580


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
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) {x y : GramM D}
    (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y) : 0 ≤ rows_DeD D u u' s x y := by
  have hg2 := two_le_gg_of_count_hypotheses h.hH.1
  have h1 := rows_KZ_pos Y h gx
  have h2 := rows_KZ_pos Y h gy
  have h3 := rows_Tr_pos D u
  have : 0 ≤ gg D := by linarith
  unfold rows_DeD
  positivity
end Formalism.MainNotions.BridgeLemma₂
