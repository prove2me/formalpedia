-- Prove2me | solution 1 for GlobalTheory.T.howeDualityUpward_of_localThetaSplitPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:59:53.583077+00:00
-- url     : https://prove2.me/submissions/524728d1-5202-4347-ab10-8bb766b84fd4

import Mathlib
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlaces
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_b7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlacesStatement
import Theorems.hex_12.hex_88.Thm_GlobalTheory_RowTie_howeUp_of_pairLift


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
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (i : N.Loc), GlobalTheory.RowTie.PairLift N A i → GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i → GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.HoweUp N A i := by
  first | exact @GlobalTheory.RowTie.howeUp_of_pairLift | exact GlobalTheory.RowTie.howeUp_of_pairLift | (intros; apply GlobalTheory.RowTie.howeUp_of_pairLift <;> assumption)
end _root_.GlobalTheory.T
