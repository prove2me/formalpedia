-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.residue_operator_at_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:14.704746+00:00
-- url     : https://prove2.me/submissions/8d6efbc7-90a2-4873-a2f0-4912dad4b457

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_fa.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ap_mul
import Theorems.hex_ba.hex_bf.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_nil
import Theorems.hex_84.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_step
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
    ∀ (w : List (Wd.Letter ℂ S)), Wd.Good w → ∀ F : X,
      ap (RRop QQ w Wd.e1 Wd.e1) F = w.reverse.foldr (fun l H => ap (QQ l.pt 0 0) H) F
  | [], _, F => by rw [RRop_nil, if_pos rfl]; rfl
  | l :: w, hG, F => by
    obtain ⟨hN, hS, hP⟩ := hG
    have hN' := hN
    rw [List.map_cons, List.nodup_cons] at hN'
    rw [List.pairwise_cons] at hP
    have hGw : Wd.Good w := ⟨hN'.2, fun l' h => hS l' (List.mem_cons_of_mem _ h), hP.2⟩
    rw [RRop_step hQ l w hN hP.1, ap_mul, solution hQ w hGw]
    simp [List.reverse_cons, List.foldr_append]
end Formalism.FourierDecayAlt.P.Dx1.LZ
