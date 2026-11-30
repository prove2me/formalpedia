-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:39.899078+00:00
-- url     : https://prove2.me/submissions/23dae8cb-70e9-4b40-bff5-465bdc3e3d9b

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_50.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_Mr_le
import Theorems.hex_89.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_Mr_gt
import Theorems.hex_b0.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_prod_iota
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution (R0 : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ)
    (c : Fin (r + k) → Fin (2 * r + k + 1) → ℂ) :
    (Mr k r R0 (fun l => ∑ j, c l j • bvec j)).det =
      ∑ J : Fin (r + k) → Fin (2 * r + k + 1), (∏ l, c l (J l)) * (Mr k r R0 (fun l => bvec (J l))).det := by
  classical
  set A : Fin (2 * r + k + 1) → Finset (Fin (2 * r + k + 1)) := fun q => if q.val ≤ r then {q} else Finset.univ
    with hA
  set g : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → (Fin (2 * r + k + 1) → ℂ) := fun q j =>
    if h : q.val ≤ r then R0 q else c ⟨q.val - r - 1, by omega⟩ j • bvec j with hg
  have e1 : (Mr k r R0 (fun l => ∑ j, c l j • bvec j) : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ) =
      fun q => ∑ j ∈ A q, g q j := by
    funext q
    by_cases h : q.val ≤ r
    · rw [Mr_le _ _ h]; simp [hA, hg, h]
    · rw [Mr_gt _ _ h]; simp [hA, hg, h]
  have hmul := (Matrix.detRowAlternating (n := Fin (2 * r + k + 1)) (R := ℂ)).toMultilinearMap.map_sum_finset g A
  have e2 : (Mr k r R0 (fun l => ∑ j, c l j • bvec j)).det = ∑ ρ ∈ Fintype.piFinset A,
      Matrix.detRowAlternating (fun q => g q (ρ q)) := by
    rw [Matrix.det, e1]
    exact hmul
  rw [e2]
  refine Finset.sum_nbij' (fun ρ l => ρ (iota k r l)) (PhiJ k r) ?_ ?_ ?_ ?_ ?_
  · intro ρ _; exact Finset.mem_univ _
  · intro J _
    rw [Fintype.mem_piFinset]
    intro q
    by_cases h : q.val ≤ r
    · simp [hA, PhiJ, h]
    · simp [hA, h]
  · intro ρ hρ
    rw [Fintype.mem_piFinset] at hρ
    funext q
    by_cases h : q.val ≤ r
    · have := hρ q
      simp only [hA, h, if_true, Finset.mem_singleton] at this
      simp [PhiJ, h, this]
    · simp only [PhiJ, dif_neg h]
      congr 1; ext; simp only [iota]; omega
  · intro J _
    funext l
    have h : ¬ (iota k r l).val ≤ r := by simp only [iota]; omega
    simp only [PhiJ, dif_neg h]
    congr 1; ext; simp only [iota]; omega
  · intro ρ hρ
    rw [Fintype.mem_piFinset] at hρ
    set J : Fin (r + k) → Fin (2 * r + k + 1) := fun l => ρ (iota k r l) with hJ
    set cf : Fin (2 * r + k + 1) → ℂ := fun q =>
      if h : q.val ≤ r then 1 else c ⟨q.val - r - 1, by omega⟩ (ρ q) with hcf
    have e3 : (fun q => g q (ρ q)) = fun q => cf q • (Mr k r R0 (fun l => bvec (J l))) q := by
      funext q
      by_cases h : q.val ≤ r
      · rw [Mr_le _ _ h]; simp [hg, hcf, h]
      · have hq : ρ q = J ⟨q.val - r - 1, by omega⟩ := by
          simp only [hJ]; congr 1; ext; simp only [iota]; omega
        rw [Mr_gt _ _ h]
        simp only [hg, hcf, dif_neg h]
        rw [hq]
    rw [e3]
    have e4 := (Matrix.detRowAlternating (n := Fin (2 * r + k + 1)) (R := ℂ)).toMultilinearMap.map_smul_univ cf
      (Mr k r R0 (fun l => bvec (J l)))
    simp only [AlternatingMap.coe_multilinearMap] at e4
    rw [e4, smul_eq_mul, ← Matrix.det]
    congr 1
    rw [prod_iota cf (fun q h => by simp [hcf, h])]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    have h : ¬ (iota k r l).val ≤ r := by simp only [iota]; omega
    simp only [hcf, dif_neg h, hJ]
    congr 1; ext; simp only [iota]; omega
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
