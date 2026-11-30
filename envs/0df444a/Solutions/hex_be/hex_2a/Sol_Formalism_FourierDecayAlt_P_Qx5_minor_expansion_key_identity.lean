-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.minor_expansion_key_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:33:58.110054+00:00
-- url     : https://prove2.me/submissions/af4d582c-8084-4a30-9a54-fd0d3e9d2ccc

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_a8.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx5_expFirstCol
import Theorems.hex_55.hex_96.Thm_Formalism_FourierDecayAlt_P_Qx5_swap_list
import Theorems.hex_cc.hex_af.Thm_Formalism_FourierDecayAlt_P_Qx5_core_swap
import Theorems.hex_48.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx5_comp_succ_succAbove
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {E : Fin n → Fin n → A} {η : Fin n → A} {x : Fin n → ℂ} {ζ : A}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (h : CovRel E η x ζ) {t : ℕ} (a b : Fin (t + 2) → Fin n) (w : ℂ) (q : Fin (t + 1)) :
    ∑ l : Fin (t + 2), ((-1 : ℂ) ^ (l : ℕ)) • (Tm E w (a l) (b 0) *
        ∑ p : Fin (t + 1), ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * x ((b ∘ Fin.succ) q)) •
          (η ((a ∘ l.succAbove) p) * qminor E ((a ∘ l.succAbove) ∘ p.succAbove) ((b ∘ Fin.succ) ∘ q.succAbove) (w - 1 - 1))) =
      ∑ p : Fin (t + 2), ((-1 : ℂ) ^ ((p : ℕ) + (q.succ : ℕ)) * x (b q.succ)) •
        (η (a p) * qminor E (a ∘ p.succAbove) (b ∘ q.succ.succAbove) (w - 1)) := by
  have hc := core_swap h a (b 0) w
    (fun l p => qminor E ((a ∘ l.succAbove) ∘ p.succAbove) ((b ∘ Fin.succ) ∘ q.succAbove) (w - 1 - 1))
    (fun p l => by simp only [swap_list])
  have L1 : ∑ l : Fin (t + 2), ((-1 : ℂ) ^ (l : ℕ)) • (Tm E w (a l) (b 0) *
        ∑ p : Fin (t + 1), ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * x ((b ∘ Fin.succ) q)) •
          (η ((a ∘ l.succAbove) p) * qminor E ((a ∘ l.succAbove) ∘ p.succAbove) ((b ∘ Fin.succ) ∘ q.succAbove) (w - 1 - 1))) =
      ((-1 : ℂ) ^ (q : ℕ) * x (b q.succ)) • ∑ l : Fin (t + 2), ∑ p : Fin (t + 1),
        ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) • (Tm E w (a l) (b 0) * (η (a (l.succAbove p)) *
          qminor E ((a ∘ l.succAbove) ∘ p.succAbove) ((b ∘ Fin.succ) ∘ q.succAbove) (w - 1 - 1))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_smul_comm, smul_smul, smul_smul]
    simp only [Function.comp]
    congr 1
    ring
  have R1 : ∑ p : Fin (t + 2), ((-1 : ℂ) ^ ((p : ℕ) + (q.succ : ℕ)) * x (b q.succ)) •
        (η (a p) * qminor E (a ∘ p.succAbove) (b ∘ q.succ.succAbove) (w - 1)) =
      ((-1 : ℂ) ^ (q : ℕ) * x (b q.succ)) • -∑ p : Fin (t + 2), ∑ l : Fin (t + 1),
        ((-1 : ℂ) ^ ((p : ℕ) + (l : ℕ))) • (η (a p) * (Tm E (w - 1) (a (p.succAbove l)) (b 0) *
          qminor E ((a ∘ p.succAbove) ∘ l.succAbove) ((b ∘ Fin.succ) ∘ q.succAbove) (w - 1 - 1))) := by
    rw [← Finset.sum_neg_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expFirstCol E (a ∘ p.succAbove) (b ∘ q.succ.succAbove) (w - 1), comp_succ_succAbove, Finset.mul_sum,
      ← Finset.sum_neg_distrib, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_smul, ← neg_smul, smul_smul]
    simp only [Function.comp, Fin.succ_succAbove_zero, Fin.val_succ]
    congr 1
    ring
  rw [L1, R1, hc]
end Formalism.FourierDecayAlt.P.Qx5
