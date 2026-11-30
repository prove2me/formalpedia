-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sigma_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:05:46.306688+00:00
-- url     : https://prove2.me/submissions/ed216a46-7b47-411b-9f54-ea1c347a4441

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_6e.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_strictMono
import Theorems.hex_58.hex_47.Thm_Formalism_MainNotions_ColumnSystems_Pf_filter_len_iff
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) (hp : 1 < p) (TT : Finset (Fin n')) (bT : Fin n' → ℕ) (a : ℕ) (b' Y La E0 : ℝ)
    (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    (i : ℕ) < (segData p TT bT a b' Y La E0 j).sigma ↔ (p : ℝ) ^ ((segDists TT j).get i) < (a : ℝ) / b' := by
  show (i : ℕ) < ((List.finRange (segS TT j)).filter
    (fun i => decide ((p : ℝ) ^ ((segDists TT j).get i) < (a : ℝ) / b'))).length ↔ _
  refine filter_len_iff (fun i => (p : ℝ) ^ ((segDists TT j).get i) < (a : ℝ) / b') ?_ i
  intro i i' hii' h
  refine lt_of_le_of_lt ?_ h
  exact pow_le_pow_right₀ (by exact_mod_cast hp.le) ((dist_strictMono TT j).monotone hii')
end Formalism.MainNotions.ColumnSystems.Pf
