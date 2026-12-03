-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.RRop_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:35:44.757717+00:00
-- url     : https://prove2.me/submissions/1f9994c2-ad81-40d3-8fa6-b88fbbfe88c6

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_94.hex_5a.Thm_P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c
import Theorems.hex_96.hex_10.Thm_P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_mul_zero__7f24b923db7a
import Theorems.hex_76.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_orderedCechToCatCochainsOne_apply_valueAtSubset
import Theorems.hex_d8.hex_5e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_free_TTop
import Theorems.hex_59.hex_22.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_transfer_corner_column
import Theorems.hex_66.hex_88.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ins_col
import Theorems.hex_de.hex_63.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_cons
import Theorems.hex_e2.hex_06.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_RRop
import Theorems.hex_74.hex_4b.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_free_RRop
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (hQ : ∀ Y a b, Z0 (QQ Y a b)) (l : Wd.Letter ℂ S) (w : List (Wd.Letter ℂ S))
    (hN : ((l :: w).map Wd.Letter.intersection_update_fsHerm_neg_one).Nodup) (hR : ∀ l' ∈ w, Wd.RegL l' l.pt) :
    RRop QQ (l :: w) Wd.e1 Wd.e1 = RRop QQ w Wd.e1 Wd.e1 * QQ l.pt 0 0 := by
  rw [List.map_cons, List.nodup_cons] at hN
  obtain ⟨hlw, hN'⟩ := hN
  have hF : ∀ i j, Free l.intersection_update_fsHerm_neg_one ((if l.plus then TTop QQ w l.pt else (TTop QQ w l.pt).transpose) i j) := by
    intro i j
    split_ifs
    · exact free_TTop hQ w _ hlw _ i j
    · exact free_TTop hQ w _ hlw _ j i
  have h00 : (if l.plus then TTop QQ w l.pt else (TTop QQ w l.pt).transpose) 0 0 = TTop QQ w l.pt 0 0 := by
    split_ifs <;> rfl
  rw [RRop_cons, Fintype.sum_eq_single Wd.e1]
  · rw [ins_col _ hF (orderedCechToCatCochainsOne_apply_valueAtSubset _), h00, transfer_corner_column hQ w l.pt hN' hR Wd.e1, if_pos rfl]
  · intro u hu
    by_cases hus : u l.intersection_update_fsHerm_neg_one = 0
    · rw [ins_col _ hF hus, h00, transfer_corner_column hQ w l.pt hN' hR u, if_neg hu, mul_zero' (z0_RRop hQ w Wd.e1 u)]
    · rw [free_RRop hQ w l.intersection_update_fsHerm_neg_one hlw Wd.e1 u (by rw [orderedCechToCatCochainsOne_apply_valueAtSubset]; exact Ne.symm hus), zero_mul']
end Formalism.FourierDecayAlt.P.Dx1.LZ
