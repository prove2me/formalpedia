-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_DeZ_nonneg_1f823e78f332
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:02.154598+00:00
-- url     : https://prove2.me/submissions/4c6d9abd-03bb-4c30-bfe8-8a10c26eeef0

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND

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
theorem _root_.solution (D : D7) (hg : 0 ≤ gg D) (u u' : D.what₂.Word) (s : ℕ) (x y : GramM D) : 0 ≤ rows_DeZ D u u' s x y := by
  unfold rows_DeZ; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
end Formalism.MainNotions.BridgeLemma₂
