-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.unitB_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:50:46.699883+00:00
-- url     : https://prove2.me/submissions/f6b1fcd7-f929-4eed-ab47-86a9e6009080

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
attribute [local simp] PI.QnWCellW.cN_val


section
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section typ
variable {k i r' : ℕ}
private theorem levPos_injective : Function.Injective (levPos k i r') := by
  intro a b h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [levPos, Fin.val_mk] at h'
  omega
private theorem liftVec_apply_levPos (x : Fin (2 * r' + k + 1) → ℂ) (j : Fin (2 * r' + k + 1)) :
    liftVec k i r' x (levPos k i r' j) = x j := by
  have hj := j.isLt
  have hj' : (j : ℕ) ≤ 2 * r' + k := by omega
  simp [liftVec, levPos, hj']
  all_goals first
    | (intro h; omega)
    | rw [if_pos hj']
    | rfl
private theorem liftVec_apply_eq_zero_of_not_mem_range (x : Fin (2 * r' + k + 1) → ℂ) (p : Fin (2 * (i + r') + k + 1))
    (hp : p ∉ Set.range (levPos k i r')) : liftVec k i r' x p = 0 := by
  simp only [liftVec]
  split_ifs with hc
  · exfalso
    apply hp
    refine ⟨⟨p.val - i, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [levPos, Fin.val_mk]
    omega
  · rfl
private theorem liftVec_dotProduct_eq_dotProduct_levPos (x : Fin (2 * r' + k + 1) → ℂ) (w : Fin (2 * (i + r') + k + 1) → ℂ) :
    liftVec k i r' x ⬝ᵥ w = x ⬝ᵥ (fun j => w (levPos k i r' j)) := by
  unfold dotProduct
  symm
  apply Fintype.sum_of_injective (levPos k i r') levPos_injective
  · intro p hp
    simp only [liftVec_apply_eq_zero_of_not_mem_range x p hp, zero_mul]
  · intro j
    simp only [liftVec_apply_levPos]
private theorem hpk_levPos_levPos (j q : Fin (2 * r' + k + 1)) :
    Hpk k (i + r') (levPos k i r' j) (levPos k i r' q) = Hpk k r' j q := by
  obtain ⟨jv, hjv⟩ := j
  obtain ⟨qv, hqv⟩ := q
  simp only [Hpk, levPos, Fin.ext_iff, Fin.val_mk]
  have e1 : (jv + i < i + r' ∧ jv + i + (qv + i) = 2 * (i + r') + k) ↔ (jv < r' ∧ jv + qv = 2 * r' + k) := by
    omega
  have e2 : (qv + i < i + r' ∧ jv + i + (qv + i) = 2 * (i + r') + k) ↔ (qv < r' ∧ jv + qv = 2 * r' + k) := by
    omega
  have e3 : (i + r' ≤ jv + i ∧ jv + i ≤ i + r' + k ∧ jv + i = qv + i) ↔ (r' ≤ jv ∧ jv ≤ r' + k ∧ jv = qv) := by
    omega
  have e4 : (jv + i = i + r' + k) ↔ (jv = r' + k) := by
    omega
  simp only [e1, e2, e3, e4]
private theorem hpk_levPos_apply_eq_zero_of_outside (j : Fin (2 * r' + k + 1)) (q : Fin (2 * (i + r') + k + 1))
    (hq : ¬(i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i)) :
    Hpk k (i + r') (levPos k i r' j) q = 0 := by
  have hj := j.isLt
  have hq' := q.isLt
  simp only [Hpk, levPos, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> (try split_ifs) <;> (try split_ifs) <;> first | rfl | (exfalso; omega)
private theorem hpk_mulVec_liftVec_apply_levPos (x : Fin (2 * r' + k + 1) → ℂ) (j : Fin (2 * r' + k + 1)) :
    (Hpk k (i + r') *ᵥ liftVec k i r' x) (levPos k i r' j) = (Hpk k r' *ᵥ x) j := by
  simp only [Matrix.mulVec]
  rw [dotProduct_comm, liftVec_dotProduct_eq_dotProduct_levPos]
  simp only [hpk_levPos_levPos]
  exact dotProduct_comm _ _
private theorem star_liftVec (y : Fin (2 * r' + k + 1) → ℂ) :
    star (liftVec k i r' y) = liftVec k i r' (star y) := by
  funext p
  simp only [liftVec, Pi.star_apply]
  split_ifs <;> simp
private theorem herm_hpk_liftVec_liftVec (x y : Fin (2 * r' + k + 1) → ℂ) :
    herm (Hpk k (i + r')) (liftVec k i r' x) (liftVec k i r' y) = herm (Hpk k r') x y := by
  unfold herm
  rw [star_liftVec, liftVec_dotProduct_eq_dotProduct_levPos]
  congr 1
  funext j
  exact hpk_mulVec_liftVec_apply_levPos x j
private theorem herm_bvec_liftVec_eq_zero_of_outside (y : Fin (2 * r' + k + 1) → ℂ) (q : Fin (2 * (i + r') + k + 1))
    (hq : ¬(i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i)) :
    herm (Hpk k (i + r')) (bvec q) (liftVec k i r' y) = 0 := by
  unfold herm
  rw [star_liftVec, liftVec_dotProduct_eq_dotProduct_levPos]
  have h0 : (fun j => (Hpk k (i + r') *ᵥ bvec q) (levPos k i r' j)) = 0 := by
    funext j
    simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply, hpk_levPos_apply_eq_zero_of_outside j q hq]
  rw [h0, dotProduct_zero]
private theorem liftVec_apply_of_mid (x : Fin (2 * r' + k + 1) → ℂ) (p : Fin (2 * (i + r') + k + 1))
    (hp : i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i) : liftVec k i r' x p = x ⟨p.val - i, by omega⟩ := by
  simp only [liftVec]
  rw [dif_pos hp]
private theorem bvec_eq_liftVec_bvec_of_mid (q : Fin (2 * (i + r') + k + 1)) (hq : i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i) :
    bvec q = liftVec k i r' (bvec (⟨q.val - i, by omega⟩ : Fin (2 * r' + k + 1))) := by
  funext p
  simp only [bvec, liftVec, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> (try split_ifs) <;> (try split_ifs) <;> first | rfl | (exfalso; omega)
variable {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
end typ
section cast
variable {k : ℕ}
end cast
section haar
variable {k r' : ℕ}
end haar
section cut
variable (P : M.Par)
end cut
end Formalism.FourierDecayAlt.P.JCTx5
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution {m : ℕ} (Bs : Fin m → Fin (2 * r' + k + 1) → ℂ) (a b : Fin m) :
    unitB (Hpk k (i + r')) (fun c => liftVec k i r' (Bs c)) a b =
      PIQnLT.Lz k i r' (unitB (Hpk k r') Bs a b) := by
  unfold unitB
  ext p q
  unfold PIQnLT.Lz
  simp only [Matrix.of_apply]
  by_cases hp : i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i
  · by_cases hq : i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i
    · rw [dif_pos hp, dif_pos hq, liftVec_apply_of_mid _ p hp, bvec_eq_liftVec_bvec_of_mid q hq, herm_hpk_liftVec_liftVec]
    · rw [dif_pos hp, dif_neg hq, herm_bvec_liftVec_eq_zero_of_outside _ q hq, mul_zero]
  · rw [dif_neg hp]
    have h0 : liftVec k i r' (Bs a) p = 0 := by
      simp only [liftVec]
      rw [dif_neg hp]
    rw [h0, zero_mul]
end Formalism.FourierDecayAlt.P.JCTx5
