-- Prove2me | solution 1 for GlobalTheory.BK.XiTriv.Y_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:28.941068+00:00
-- url     : https://prove2.me/submissions/6dae64fc-d937-4ccd-882e-9a0029c35807

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRigidFunctionsClosedDiscOfAdicLimitStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZeroStatement
import Definitions.hex_56.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNormStatement
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Theorems.hex_31.hex_b7.Thm_GlobalTheory_BK_XiTriv_frobA
import Theorems.hex_a4.hex_c9.Thm_GlobalTheory_BK_XiTriv_convB
import Theorems.hex_0a.hex_d1.Thm_GlobalTheory_BK_XiTriv_frob_map_mul
import Theorems.hex_2a.hex_1a.Thm_GlobalTheory_BK_XiTriv_frob_map_one
import Theorems.hex_cb.hex_3b.Thm_GlobalTheory_BK_XiTriv_dvd_mul_mul_apply
import Theorems.hex_32.hex_0d.Thm_GlobalTheory_BK_PhiMod_mx_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.XiTriv
open PowerSeries Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
variable [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
namespace GlobalTheory.BK.XiTriv
theorem _root_.solution (P : PhiMod O K l e a ι) {k : ℝ} (hk : 1 / ((e : ℝ) * l) < k) (τ : ZMod a) (i j : ι) :
    (P.mxInv τ * P.xiMat τ) i j ∈ R O K l k := by
  have hk0 : 0 < k := by
    have h1 := NeZero.pos e
    have h2 := (Fact.out : l.Prime).pos
    exact lt_trans (by positivity) hk
  refine convB O K l a ι k hk0 (fun τ => (P.mx (τ - 1)).map (frob K l))
    (fun τ => (P.mxInv τ).map constantCoeff) (fun n τ => P.mxInv τ * P.xiSeq (n + 1) τ)
    (fun τ => P.mxInv τ * P.xiMat τ) (fun τ i j => frobA O K l e k hk _ (P.mx_mem _ i j))
    (fun τ => ?_) (fun n τ => ?_) (fun n τ i j => ?_) τ i j
  · rw [PhiMod.xiSeq_succ, PhiMod.xiSeq_zero, frob_map_one, Matrix.mul_one, ← Matrix.mul_assoc,
      PhiMod.mxInv_mul_mx, Matrix.one_mul]
  · rw [PhiMod.xiSeq_succ P (n + 1), ← frob_map_mul, ← Matrix.mul_assoc (P.mx (τ - 1)),
      PhiMod.mx_mul_mxInv, Matrix.one_mul, ← Matrix.mul_assoc (P.mxInv τ), ← Matrix.mul_assoc (P.mxInv τ),
      PhiMod.mxInv_mul_mx, Matrix.one_mul]
  · have h : P.mxInv τ * P.xiMat τ - P.mxInv τ * P.xiSeq (n + 1) τ =
        P.mxInv τ * (P.xiMat τ - P.xiSeq (n + 1) τ) * 1 := by
      rw [Matrix.mul_one, Matrix.mul_sub]
    rw [← Matrix.sub_apply, h]
    exact dvd_mul_mul_apply _ _ _ (fun i j => (pow_dvd_pow _ (by omega)).trans
      (P.xiMat_sub_dvd (n + 1) τ i j)) i j
end GlobalTheory.BK.XiTriv
