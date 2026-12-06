-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.isTest2J_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:38.218958+00:00
-- url     : https://prove2.me/submissions/ed0d2a90-4db8-4503-b302-2b7534eedc04

import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_6c.hex_33.Thm_PositivityTheory_Rg_BcB_isTest_zero
import Theorems.hex_25.hex_15.Thm_PositivityTheory_Rg_BcB_regSupp_zero
import Theorems.hex_9c.hex_c4.Thm_PositivityTheory_Rg_BcB_veryCusp_zero
import Theorems.hex_30.hex_c0.Thm_ReciprocityTheory_L2DbarEstimates_C_isTest_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PSumH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (r : ℝ) : IsTest2J (0 : GA E a × GA E b → ℂ) r :=
  ⟨⟨continuous_const, HasCompactSupport.zero, fun _ h => absurd rfl h,
    fun _ => ⟨isTest_zero, regSupp_zero, fun _ _ _ => veryCusp_zero⟩,
    fun _ => ⟨isTest_zero, regSupp_zero, fun _ _ _ => veryCusp_zero⟩⟩,
    ⊤, ⊤, isOpen_univ, isOpen_univ, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
end PositivityTheory.Rg.BcB.CG
