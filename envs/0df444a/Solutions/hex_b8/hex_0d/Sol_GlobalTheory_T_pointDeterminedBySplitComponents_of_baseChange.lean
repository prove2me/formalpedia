-- Prove2me | solution 1 for GlobalTheory.T.pointDeterminedBySplitComponents_of_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:05:57.577073+00:00
-- url     : https://prove2.me/submissions/75cc1579-148f-465d-b7fa-e42dcfb635f2

import Mathlib
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDeterminedBySplitComponentsOfBaseChange
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDeterminedBySplitComponentsOfBaseChangeStatement
import Theorems.hex_a0.hex_be.Thm_GlobalTheory_PtOfLocSplit_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (i : N.Loc), GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.PtOfLoc N A i := by
  first | exact @GlobalTheory.PtOfLocSplit.main | exact GlobalTheory.PtOfLocSplit.main | (intros; apply GlobalTheory.PtOfLocSplit.main <;> assumption)
end _root_.GlobalTheory.T
