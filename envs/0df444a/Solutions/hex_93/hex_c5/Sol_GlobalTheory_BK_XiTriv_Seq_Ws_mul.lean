-- Prove2me | solution 1 for GlobalTheory.BK.XiTriv.Seq.Ws_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:13:52.681917+00:00
-- url     : https://prove2.me/submissions/d9845289-cdd4-46e3-a693-77b17082567c

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRigidFunctionsClosedDiscOfAdicLimitStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZeroStatement
import Definitions.hex_56.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNormStatement
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Theorems.hex_0a.hex_d1.Thm_GlobalTheory_BK_XiTriv_frob_map_mul
import Theorems.hex_2a.hex_1a.Thm_GlobalTheory_BK_XiTriv_frob_map_one
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_BK_XiTriv_Seq_Ws_zero
import Theorems.hex_29.hex_75.Thm_GlobalTheory_BK_XiTriv_Seq_Ws_succ
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.XiTriv
open PowerSeries Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
open GlobalTheory.BK.XiTriv.Seq
variable (P : PhiMod O K l e a ι)
namespace GlobalTheory.BK.XiTriv.Seq
theorem _root_.solution (n : ℕ) (τ : ZMod a) : Ws P n τ * P.xiSeq n τ = 1 := by
  induction n generalizing τ with
  | zero => rw [Ws_zero, PhiMod.xiSeq_zero, Matrix.one_mul]
  | succ n ih =>
    have h1 := P.mxInv_mul_mx τ
    have h3 : (P.mx0 τ).map C * ((P.mxInv τ).map constantCoeff).map C = 1 := by
      rw [← Matrix.map_mul, P.matrix_mul_inv_const_eq_one τ, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [PhiMod.xiSeq_succ, Ws_succ]
    calc _ = (P.mx0 τ).map C * (Ws P n (τ - 1)).map (frob K l) * (P.mxInv τ * P.mx τ) *
          (P.xiSeq n (τ - 1)).map (frob K l) * ((P.mxInv τ).map constantCoeff).map C := by
          simp only [Matrix.mul_assoc]
      _ = (P.mx0 τ).map C * ((Ws P n (τ - 1) * P.xiSeq n (τ - 1)).map (frob K l)) *
          ((P.mxInv τ).map constantCoeff).map C := by
          rw [h1, frob_map_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [ih, frob_map_one, Matrix.mul_one, h3]
end GlobalTheory.BK.XiTriv.Seq
