-- Prove2me | solution 1 for GlobalTheory.HalfPeriodProduct.tendsto_sq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:27.504971+00:00
-- url     : https://prove2.me/submissions/a9f7d925-c840-4f65-a787-8a33d3fcb03f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
import Theorems.hex_5a.hex_09.Thm_Formalism_L2_Th1_F_IsogenyPAux_P_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.HalfPeriodProduct
theorem _root_.solution (M : PeriodPair) (c : ℂ) :
    Tendsto (fun z => z ^ 2 * (M.weierstrassP z - c)) (𝓝[≠] 0) (𝓝 1) := by
  have hE : ContinuousAt (M.weierstrassPExcept 0) 0 := (M.analyticAt_weierstrassPExcept 0).continuousAt
  have h1 : Tendsto (fun z : ℂ => z ^ 2 * (M.weierstrassPExcept 0 z - c) + 1) (𝓝[≠] 0)
      (𝓝 (0 ^ 2 * (M.weierstrassPExcept 0 0 - c) + 1)) := by
    refine (((continuous_pow 2).continuousAt.tendsto.mul (hE.tendsto.sub tendsto_const_nhds)).add
      tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  rw [IsogenyPAux.P_local M 0 M.lattice.zero_mem z, sub_zero]
  field_simp
  ring
end GlobalTheory.HalfPeriodProduct
