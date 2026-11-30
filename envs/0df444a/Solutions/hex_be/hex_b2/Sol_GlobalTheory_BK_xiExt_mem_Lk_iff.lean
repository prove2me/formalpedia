-- Prove2me | solution 1 for GlobalTheory.BK.xiExt_mem_Lk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:34:03.566793+00:00
-- url     : https://prove2.me/submissions/6e42b432-baf1-49f1-8cb5-342e5c6b79df

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRigidFunctionsClosedDiscOfAdicLimitStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZeroStatement
import Definitions.hex_56.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNormStatement
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Theorems.hex_91.hex_a3.Thm_GlobalTheory_BK_XiTriv_mulVec_mem
import Theorems.hex_b9.hex_09.Thm_GlobalTheory_BK_XiTriv_Y_mem
import Theorems.hex_f8.hex_7a.Thm_GlobalTheory_BK_XiTriv_Yi_mem
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.BK
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] (P : PhiMod O K l e a ι) (k : ℝ), 1 / ((e : ℝ) * l) < k → ∀ w : Vec K a ι, P.xiExt w ∈ P.Lk k ↔ w ∈ P.Mext (R O K l k) := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ P k hk w
  have hprod (τ : ZMod a) : ((P.xiMat τ)⁻¹ * P.mx τ) * (P.mxInv τ * P.xiMat τ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P.mx τ), PhiMod.mx_mul_mxInv, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (P.isUnit_det_xiMat τ)]
  constructor
  · intro h
    refine mem_tot.2 fun τ => ?_
    have h1 := P.mem_extc_iff.1 (mem_tot.1 h τ)
    rw [PhiMod.xiExt_apply, Matrix.mulVec_mulVec] at h1
    have h2 := XiTriv.mulVec_mem (XiTriv.Yi_mem P hk τ) h1
    rwa [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec] at h2
  · intro h
    refine mem_tot.2 fun τ => P.mem_extc_iff.2 ?_
    rw [PhiMod.xiExt_apply, Matrix.mulVec_mulVec]
    exact XiTriv.mulVec_mem (XiTriv.Y_mem P hk τ) (mem_tot.1 h τ)
end GlobalTheory.BK
