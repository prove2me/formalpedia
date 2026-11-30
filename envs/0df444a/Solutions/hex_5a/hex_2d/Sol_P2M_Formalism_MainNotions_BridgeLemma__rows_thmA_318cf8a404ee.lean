-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_318cf8a404ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:05.489672+00:00
-- url     : https://prove2.me/submissions/fc37ebef-6384-4fbd-890b-1be892523dca

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_primeHyp_of_stand
import Theorems.hex_82.hex_8f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81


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
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hThA : VanishingOnXAndXPlus.adm14 D u u') (hSt : Cnt.Stand D u u') (p : D.s.Pair u u')
    (hG1 : D.s.Gterm (D.s.pfst p) ≠ 0) (hG2 : D.s.Gterm (D.s.psnd p) ≠ 0) (hs : 2 ≤ D.s.s0 p) :
    UnitaryVolumeMass.ThmA D (X.abelian₂ (D.s.pfst p)) (Tu D u) (Tu D u') (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p))
      (X.fl' (D.s.psnd p)) (X.beta p) := by
  have t1 := (rows_isTermF Y (D.s.pfst p) hG1).1
  have t2 := (rows_isTermF Y (D.s.psnd p) hG2).1
  rw [← X.pLam p] at t2
  rw [← Y.fl_eq (D.s.pfst p)] at t1 t2
  refine hThA _ _ _ _ _ (X.fixed _) (VanishingOnXAndXPlus.primeHyp_of_stand D u u' hSt) t1 t2 (X.isPair p) ?_
  rw [← X.s0_eq p]; exact hs
end Formalism.MainNotions.BridgeLemma₂
