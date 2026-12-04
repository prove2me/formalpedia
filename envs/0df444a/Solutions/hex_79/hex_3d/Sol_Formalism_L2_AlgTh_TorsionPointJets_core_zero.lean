-- Prove2me | solution 1 for Formalism.L2.AlgTh.TorsionPointJets.core_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:31:53.94632+00:00
-- url     : https://prove2.me/submissions/a61a0add-7bb9-426b-bef0-17e6209ce24e

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_d1.hex_d8.Thm_P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_neg__1e2ad3f30772
import Theorems.hex_39.hex_ea.Thm_Formalism_L2_AlgTh_TorsionPointJets_subst_e_l
import Theorems.hex_a0.hex_4e.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_int
import Theorems.hex_22.hex_0a.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_ph
import Theorems.hex_3a.hex_aa.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_fExp
import Theorems.hex_92.hex_b9.Thm_Formalism_L2_AlgTh_TorsionPointJets_mem_ball
import Theorems.hex_1c.hex_ea.Thm_Formalism_L2_AlgTh_TorsionPointJets_norm_jets
import Theorems.hex_a9.hex_03.Thm_Formalism_ELL_VeluIntegrality_mem_ball
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a0.hex_29.Thm_Formalism_L2_Th1_B_Add0_fLog_one
import Theorems.hex_88.hex_5d.Thm_Formalism_L2_Th1_B_Add1_fLog_one
import Theorems.hex_c4.hex_c2.Thm_Formalism_L2_Th1_B_expLogRules
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_8e.hex_9a.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_mem_ball
import Theorems.hex_3c.hex_9c.Thm_Formalism_L2_Th1_E_Shape_mem_ball
import Theorems.hex_d3.hex_bd.Thm_Formalism_L2_Th1_G_jetsRing
import Theorems.hex_7d.hex_54.Thm_P2M_Formalism_L2_Th1_A_subst_neg__662fad9e4892
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
namespace Formalism.L2.AlgTh.TorsionPointJets
theorem _root_.solution {l e ph Fz G : PowerSeries K} (h : IsLogPair l e)
    (hu : IsOneUnit (Formalism.G.unitBall K) (derivative K l)) (h0 : constantCoeff ph = 0)
    (hj : ∀ i, 1 ≤ i → jet l ph i ∈ Formalism.G.unitBall K)
    (hG : G = Formalism.L2.Th1.B.fExp ph * subst l Fz) (ε : K) (hε : ‖ε‖ ≤ 1) (hGe : G = C ε * X) :
    ∀ n, ‖((n.factorial : ℕ) : K) * coeff n Fz‖ ≤ 1 := by
  have he0 : constantCoeff e = 0 := h.2.2.1
  have hse : HasSubst e := HasSubst.of_constantCoeff_zero' he0
  have JR := Formalism.L2.Th1.G.jetsRing K (Formalism.G.unitBall K) Unit
  have hEL := Formalism.L2.Th1.B.expLogRules K Unit

  have hexp0 : Formalism.L2.Th1.B.fExp (0 : PowerSeries K) = 1 := by
    rw [← Formalism.L2.Th1.B.Add1.fLog_one Formalism.L2.Th1.B.expLogRules]
    exact (hEL.2.2 1 (by simp)).2
  have hinv : Formalism.L2.Th1.B.fExp ph * Formalism.L2.Th1.B.fExp (-ph) = 1 := by
    rw [← hEL.1 ph (-ph) h0 (by rw [map_neg, neg_eq_zero]; exact h0), add_neg_cancel]
    exact hexp0
  have h1 : subst l Fz = G * Formalism.L2.Th1.B.fExp (-ph) := by
    rw [hG, mul_comm (Formalism.L2.Th1.B.fExp ph), mul_assoc, hinv, mul_one]
  have h2 : Fz = subst e (C ε * X) * subst e (Formalism.L2.Th1.B.fExp (-ph)) := by
    rw [← subst_e_l h Fz, h1, hGe, ← coe_substAlgHom hse, map_mul]

  have hV : IntPS (Formalism.G.unitBall K) (C ε * X) := by
    intro n
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one, mem_ball]; exact hε
    · rw [mul_zero]; exact (Formalism.G.unitBall K).zero_mem
  have hA := jetsIn_subst_int h hu hV
  have hj' : JetsIn (Formalism.G.unitBall K) ((subst e (-ph) : PowerSeries K) : MvPowerSeries Unit K) := by
    rw [subst_neg' hse]
    exact JR.2.2.2.1 _ (jetsIn_subst_ph h h0 hj)
  have hB := jetsIn_subst_fExp h (by simp [h0]) hj'
  have hFz : JetsIn (Formalism.G.unitBall K) (Fz : MvPowerSeries Unit K) := by
    rw [h2]
    exact JR.2.2.2.2 _ _ hA hB
  exact fun n => norm_jets hFz n
end Formalism.L2.AlgTh.TorsionPointJets
