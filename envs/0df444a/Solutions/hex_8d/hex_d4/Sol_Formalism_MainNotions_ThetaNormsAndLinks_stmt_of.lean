-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:48:10.604311+00:00
-- url     : https://prove2.me/submissions/df648025-4634-4083-bd9d-87fa59231cfb

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_2d.hex_41.Thm_Formalism_MainNotions_ThetaNormsAndLinks_gg_of_everyPlace
import Theorems.hex_74.hex_f9.Thm_Formalism_MainNotions_ThetaNormsAndLinks_share_of_everyPlace
import Theorems.hex_ca.hex_27.Thm_Formalism_MainNotions_ThetaNormsAndLinks_shareRank_of_everyPlace
import Theorems.hex_3b.hex_1c.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt1
import Theorems.hex_1a.hex_f6.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt2
import Theorems.hex_14.hex_d3.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmtS
import Theorems.hex_a0.hex_ce.Thm_Formalism_MainNotions_ThetaNormsAndLinks_run_conditions_holds
import Theorems.hex_2e.hex_bf.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt6
import Theorems.hex_0d.hex_7d.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmt6b
import Theorems.hex_7c.hex_78.Thm_Formalism_MainNotions_ThetaNormsAndLinks_stmtLK
import Theorems.hex_50.hex_d4.Thm_Formalism_MainNotions_ThetaNormsAndLinks_link_from_inputs_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : Loc8 X) (H : WeightAlgebra.KHyp)
    (C2 A2 CR CT CRd : ℝ) (h3 : CoveringRadiusFromTransference D X CRd) (h5 : GGFromIrreducibility D nch) : Stmt D L X Z H C2 A2 CR CT CRd := by
  rintro hC ⟨aI, aQ, aB, aRk, aG, a6, aSp, aS, ⟨aM, aT4, aNN, aK, aD, aW⟩, ⟨aRc, aRn, aR4, aRs, aRd⟩⟩
  have hS := stmtS D X aS
  have p5 := h5 aG
  have p6 := stmt6 D L nch a6
  have p6b := stmt6b D nch ⟨aSp, a6.2.2.2.1⟩
  exact ⟨stmt1 D X Z aI, stmt2 D X aQ, h3 aB aRk hC, gg_of_everyPlace D nch p5, share_of_everyPlace D nch p6, shareRank_of_everyPlace D nch p6b, hS,
    link_from_inputs_holds D X Z ⟨aM, a6.2.2.2.2.2, hS, aT4, aNN, aK, aD, aW⟩,
    run_conditions_holds D L X H C2 A2 CR CT CRd ⟨aRc, aRn, aR4, aRs, aRd, hS⟩,
    p5, p6, p6b, stmtLK D X ⟨aM, a6.2.2.2.2.2, hS⟩⟩
end Formalism.MainNotions.ThetaNormsAndLinks
