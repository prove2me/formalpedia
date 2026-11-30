-- Prove2me | solution 1 for GlobalTheory.T.splitComponentsDeterminedByPoint_of_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:02.58146+00:00
-- url     : https://prove2.me/submissions/0a44784b-41d0-4c40-b95b-aa6786f5f9a3

import Mathlib
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitComponentsDeterminedByPointOfBaseChange
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_41.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitComponentsDeterminedByPointOfBaseChangeStatement
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_RowTie_locOfPt_of_splitBC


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
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (i : N.Loc), GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.ThetaExh.LocOfPt N A i := by
  first | exact @GlobalTheory.RowTie.locOfPt_of_splitBC | exact GlobalTheory.RowTie.locOfPt_of_splitBC | (intros; apply GlobalTheory.RowTie.locOfPt_of_splitBC <;> assumption)
end _root_.GlobalTheory.T
