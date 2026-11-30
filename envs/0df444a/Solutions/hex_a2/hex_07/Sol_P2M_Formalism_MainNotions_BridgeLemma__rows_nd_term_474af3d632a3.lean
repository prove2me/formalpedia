-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_nd_term_474af3d632a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:36:27.739665+00:00
-- url     : https://prove2.me/submissions/5dafb529-f259-4034-a691-bb47cc58d3e3

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_8e.hex_1f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b
import Theorems.hex_1c.hex_10.Thm_Formalism_MainNotions_BridgeLemma_aT_nonneg
import Theorems.hex_a2.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_inv_c44b14a999b6
import Theorems.hex_4e.hex_89.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Zr_spec_642ea893f120
import Theorems.hex_95.hex_d0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_inv_659766e61588
import Theorems.hex_45.hex_30.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_inv_b0823b6f8e88
import Theorems.hex_78.hex_f2.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_term_L2dec_f66463bc4d59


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
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (t : D.s.Term u u')
    (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) :
    aT X t / Real.sqrt (dimPi (hc := D.hcW) u) ≤ rows_al D large₂ u u' c C2 Ch δ q (termReducedGramMatrix Y h.hH h.hHH t) := by
  obtain ⟨hEq, hGood⟩ := rows_Zr_spec Y h.hH h.hHH t hG hrel
  have h1 := rows_term_L2dec Y h.hH h.hDEC h.ha h.hb h.hp h.h6 h.hδ h.hV h.hT h.hCh t hG hrel q h.hq
  rw [← rows_nZ_inv hEq, ← rows_HHZ_inv hEq, ← rows_sizeZ_inv hEq] at h1
  have h2 : aT X t ^ 2 / dimPi (hc := D.hcW) u ≤ rows_l D large₂ c C2 Ch q (termReducedGramMatrix Y h.hH h.hHH t) * ((1 + δ) * rDD D u') /
      wordPairGramNorm D u u' (termReducedGramMatrix Y h.hH h.hHH t) := by
    rw [le_div_iff₀ (rows_nZ_pos Y h hGood)]
    calc aT X t ^ 2 / dimPi (hc := D.hcW) u * wordPairGramNorm D u u' (termReducedGramMatrix Y h.hH h.hHH t)
        = wordPairGramNorm D u u' (termReducedGramMatrix Y h.hH h.hHH t) * aT X t ^ 2 / dimPi (hc := D.hcW) u := by ring
      _ ≤ _ := h1
  have h3 : aT X t / Real.sqrt (dimPi (hc := D.hcW) u) = Real.sqrt (aT X t ^ 2 / dimPi (hc := D.hcW) u) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (aT_nonneg X t)]
  rw [h3]
  exact Real.sqrt_le_sqrt h2
end Formalism.MainNotions.BridgeLemma₂
