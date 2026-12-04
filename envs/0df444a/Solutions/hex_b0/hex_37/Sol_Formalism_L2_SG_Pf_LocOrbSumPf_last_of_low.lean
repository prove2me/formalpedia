-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:38:25.207898+00:00
-- url     : https://prove2.me/submissions/2b4d6c47-4a46-413c-86bb-317163ec6e34

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (l : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h1 : ∀ a, l a a = 1) (h2 : ∀ a b, a < b → l a b = 0) (i : Fin (n + 1)) :
    l i (Fin.last n) = if i = Fin.last n then 1 else 0 := by
  by_cases hi : i = Fin.last n
  · rw [if_pos hi, hi, h1]
  · rw [if_neg hi]; exact h2 _ _ (lt_of_le_of_ne (Fin.le_last i) hi)
end Formalism.L2.SG.Pf.LocOrbSumPf
