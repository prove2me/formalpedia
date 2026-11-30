-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.free_RRop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:12:57.355147+00:00
-- url     : https://prove2.me/submissions/826a6d2d-aa05-47e8-8275-f9b0b3b6704d

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_94.hex_5a.Thm_P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c
import Theorems.hex_96.hex_10.Thm_P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_mul_zero__7f24b923db7a
import Theorems.hex_d8.hex_5e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_free_TTop
import Theorems.hex_c0.hex_3e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_free_insOp
import Theorems.hex_ba.hex_bf.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_nil
import Theorems.hex_de.hex_63.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_cons
import Theorems.hex_e2.hex_06.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_RRop
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (hQ : ∀ Y a b, Z0 (QQ Y a b)) :
    ∀ (w : List (Wd.Letter ℂ S)) (a : S), a ∉ w.map Wd.Letter.intersection_update_fsHerm_neg_one → Free a (RRop QQ w)
  | [], a, _ => fun x y hxy => by
    have hne : x ≠ y := fun e => hxy (by rw [e])
    rw [RRop_nil, if_neg hne]
  | l :: w, a, ha => fun x y hxy => by
    have ha1 : a ≠ l.intersection_update_fsHerm_neg_one := fun e => ha (by simp [e])
    have ha2 : a ∉ w.map Wd.Letter.intersection_update_fsHerm_neg_one := fun h => ha (List.mem_cons_of_mem _ h)
    rw [RRop_cons]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hxu : x a = u a
    · have hF : ∀ i j, Free a ((if l.plus then TTop QQ w l.pt else (TTop QQ w l.pt).transpose) i j) := by
        intro i j
        split_ifs
        · exact free_TTop hQ w a ha2 _ _ _
        · exact free_TTop hQ w a ha2 _ _ _
      rw [free_insOp ha1 _ hF u y (by rw [← hxu]; exact hxy), mul_zero' (z0_RRop hQ w _ _)]
    · rw [solution hQ w a ha2 x u hxu, zero_mul']
end Formalism.FourierDecayAlt.P.Dx1.LZ
