-- Prove2me | solution 1 for GlobalTheory.BlockWindow.jointCond_TB_at_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:31.46618+00:00
-- url     : https://prove2.me/submissions/2355ae45-aa09-4384-85d7-a2232bd4cf52

import Mathlib
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpWindowOfJumpSetsStatement
import Definitions.hex_94.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindowStatement
import Definitions.hex_60.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondTBAtRange
import Theorems.hex_8f.hex_ec.Thm_GlobalTheory_BlockWindow_jointTB_iff_jointCond
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_0f.hex_82.Thm_GlobalTheory_BlockWindow_JointTB_mono
import Theorems.hex_0c.hex_43.Thm_GlobalTheory_T_hodgeTateJumpWindow_of_jumpSets
import Theorems.hex_3f.hex_6e.Thm_GlobalTheory_T_jumpWindowBlockExponentCondition_of_jumpWindow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.BlockWindow
namespace GlobalTheory.BlockWindow
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (large₂ : SizeData₂ D)
    (hJ : AdmissibleParameterJ.JumpConditions large₂) (hA : EmbeddingTypeJumps.ParametersPolynomiallyBounded large₂) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (cB : ℕ)
    (h2 : D.nd.l i ∉ D.host.small) (hq : D.nd.l i ≠ D.host.q) (hd : D.nd.l i ≠ D.host.d) (hG : GoodR D.nd i r)
    (hc : GlobalTheory.HubLoc.cBnum (D.nd.l i) ⌊2 * large₂.sc.b⌋₊ D.R.t (4 * D.R.n * D.R.nV) ≤ cB) :
    ∃ M0 h0 : ℕ, JointConditionTameBound D HW F i r π M0 h0 cB := by
  obtain ⟨ht, hW⟩ := GlobalTheory.T.hodgeTateJumpWindow_of_jumpSets D large₂ hJ hA
  have hT := GlobalTheory.T.jumpWindowBlockExponentCondition_of_jumpWindow D HW F i r π ⌊2 * large₂.sc.b⌋₊ h2 hq hd ht (hW i r hG π)
  exact ⟨_, _, (jointTB_iff_jointCond D HW F i r π _ _ _).1 (hT.mono hc)⟩
end GlobalTheory.BlockWindow
