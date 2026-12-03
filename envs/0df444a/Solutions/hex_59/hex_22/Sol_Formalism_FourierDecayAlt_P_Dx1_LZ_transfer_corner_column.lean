-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.transfer_corner_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:51.382544+00:00
-- url     : https://prove2.me/submissions/c39692cf-6ac1-4f09-89d3-83d079511c2c

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_11.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_zero_mul
import Theorems.hex_69.hex_f2.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_one_mul
import Theorems.hex_53.hex_fe.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_mul_cOp_one
import Theorems.hex_69.hex_54.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_mul_cOp_zero
import Theorems.hex_8b.hex_a4.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_mul_zero
import Theorems.hex_76.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_orderedCechToCatCochainsOne_apply_valueAtSubset
import Theorems.hex_69.hex_cd.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_residue_matrix_column
import Theorems.hex_fb.hex_e2.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_rht0_zero_zero_apply_e1_eq_indicator
import Theorems.hex_e7.hex_df.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_conj_residue_off_row
import Theorems.hex_d4.hex_35.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_nil
import Theorems.hex_6b.hex_75.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_plus
import Theorems.hex_af.hex_05.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_minus
import Theorems.hex_97.hex_d8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_TTop
import Theorems.hex_d8.hex_5e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_free_TTop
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
    ∀ (w : List (Wd.Letter ℂ S)) (Y : ℂ), (w.map Wd.Letter.intersection_update_fsHerm_neg_one).Nodup → (∀ l ∈ w, Wd.RegL l Y) →
      ∀ x : Wd.Ix S, TTop QQ w Y 0 0 x Wd.e1 = if x = Wd.e1 then QQ Y 0 0 else 0
  | [], Y, _, _, x => by rw [TTop_nil]
  | l :: w, Y, hN, hR, x => by
    rw [List.map_cons, List.nodup_cons] at hN
    have hR' : ∀ l' ∈ w, Wd.RegL l' Y := fun l' h => hR l' (List.mem_cons_of_mem _ h)
    have hl := hR l List.mem_cons_self
    have IH := solution hQ w Y hN.2 hR'
    cases hp : l.plus
    · have hd : l.pt - Y ≠ 1 := by simpa [Wd.RegL, hp] using hl
      rw [TTop_minus QQ l w Y hp, Fin.sum_univ_two]
      have h1 : ∑ u, D.cOp ((Wd.Rht0 l.intersection_update_fsHerm_neg_one (l.pt - Y) : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) 0 1 x u) * TTop QQ w Y 1 0 u Wd.e1
          = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u l.intersection_update_fsHerm_neg_one = 1
        · rw [free_TTop hQ w l.intersection_update_fsHerm_neg_one hN.1 Y 1 0 u Wd.e1 (by rw [hu, orderedCechToCatCochainsOne_apply_valueAtSubset]; decide), cOp_mul_zero]
        · rw [conj_residue_off_row _ _ _ _ hu, cOp_zero_mul]
      rw [h1, add_zero, Finset.sum_eq_single Wd.e1]
      · rw [rht0_zero_zero_apply_e1_eq_indicator _ hd, IH, if_pos rfl]
        split_ifs
        · exact cOp_one_mul _
        · exact cOp_zero_mul _
      · intro u _ hu
        rw [IH, if_neg hu, cOp_mul_zero]
      · simp
    · have hD : Y - l.pt ≠ 1 := by simpa [Wd.RegL, hp] using hl
      rw [TTop_plus QQ l w Y hp, Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single Wd.e1]
        · rw [residue_matrix_column _ hD, if_pos ⟨rfl, rfl⟩, mul_cOp_one, IH]
        · intro u _ hu
          rw [residue_matrix_column _ hD, if_neg (fun hh => hu hh.2), mul_cOp_zero (z0_TTop hQ w Y _ _ _ _)]
        · simp
      · intro m _ hm
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [residue_matrix_column _ hD, if_neg (fun hh => hm hh.1), mul_cOp_zero (z0_TTop hQ w Y _ _ _ _)]
      · simp
end Formalism.FourierDecayAlt.P.Dx1.LZ
