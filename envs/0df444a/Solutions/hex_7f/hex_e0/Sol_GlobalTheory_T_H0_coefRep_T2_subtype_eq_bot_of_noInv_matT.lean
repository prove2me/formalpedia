-- Prove2me | solution 1 for GlobalTheory.T.H0_coefRep_T2_subtype_eq_bot_of_noInv_matT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:28.14919+00:00
-- url     : https://prove2.me/submissions/31a8c0e8-021d-4a93-9168-e37ae7923e06

import Mathlib
import Definitions.hex_fc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariants
import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_dd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariantsStatement
import Theorems.hex_05.hex_5d.Thm_GlobalTheory_TateDualCoef_H0_coefRep_T2_comp_subtype_eq_bot_of_noInv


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
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (i : N.Loc) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) (Dg : Subgroup (G H.E N.Om)), GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.NoInv Dg (GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.matT N i ρ) → H0 ((Formalism.MainNotions.N.coefRep (Formalism.MainNotions.N.Glob.T2 N i ρ) (Kf N i)).comp Dg.subtype) = ⊥ := by
  first | exact @GlobalTheory.TateDualCoef.H0_coefRep_T2_comp_subtype_eq_bot_of_noInv | exact GlobalTheory.TateDualCoef.H0_coefRep_T2_comp_subtype_eq_bot_of_noInv | (intros; apply GlobalTheory.TateDualCoef.H0_coefRep_T2_comp_subtype_eq_bot_of_noInv <;> assumption)
end _root_.GlobalTheory.T
