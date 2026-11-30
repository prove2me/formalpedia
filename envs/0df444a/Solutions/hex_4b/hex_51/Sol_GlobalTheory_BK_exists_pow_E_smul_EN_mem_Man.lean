-- Prove2me | solution 1 for GlobalTheory.BK.exists_pow_E_smul_EN_mem_Man
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:46.182427+00:00
-- url     : https://prove2.me/submissions/c37b19fd-6852-4974-9d0a-6537aae78f15

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_bc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIffStatement
import Definitions.hex_b0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowSmulMonodromyMemBreuilKisin
import Theorems.hex_b6.hex_d6.Thm_GlobalTheory_BK_N_mem
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_BK_PhiMod_EN_apply
import Theorems.hex_2e.hex_14.Thm_GlobalTheory_BK_PhiMod_M_le_Man
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_af.hex_51.Thm_GlobalTheory_BK_PhiMod_conn_smul
import Theorems.hex_04.hex_6a.Thm_GlobalTheory_BK_PhiMod_conn_xiExt
import Theorems.hex_f6.hex_8e.Thm_GlobalTheory_BK_PhiMod_exists_exponents
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_14.hex_3c.Thm_GlobalTheory_BK_PhiMod_smul_mem_Mext_of_basis
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_d5.hex_a0.Thm_GlobalTheory_BK_derivative_mem_R
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_9b.hex_48.Thm_GlobalTheory_T_breuilKisin_xiExt_mem_rigidTensor_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
namespace GlobalTheory.BK
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] (P : PhiMod O K l e a ι),
    ∃ n : ℕ, ∀ m ∈ P.M, E K l e ^ n • P.EN m ∈ P.Man := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ P
  obtain ⟨α, β, hα, hβ⟩ := P.exists_exponents
  have hk : 1 / ((e : ℝ) * l) < 1 / (e : ℝ) := by
    have he : (0 : ℝ) < e := by exact_mod_cast NeZero.pos e
    have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    exact one_div_lt_one_div_of_lt he (by nlinarith)

  have hL : ∀ v ∈ P.L, E K l e ^ α • P.conn v ∈ P.Man := by
    intro v hv
    have hv' : v ∈ P.Lk (1 / (e : ℝ)) := P.ext_mono (A_le_Rpi l e) hv
    obtain ⟨w, rfl⟩ := P.xiExt.surjective v
    have hw : w ∈ P.Mext (R O K l (1 / (e : ℝ))) :=
      (GlobalTheory.T.breuilKisin_xiExt_mem_rigidTensor_iff O K l e a ι P (1 / (e : ℝ)) hk w).1 hv'
    have hNw : (fun τ i => N K (w τ i)) ∈ P.Mext (R O K l (1 / (e : ℝ))) :=
      mem_tot.2 fun τ i => N_mem (derivative_mem_R l (mem_tot.1 hw τ i))
    have h1 : P.conn (P.xiExt w) ∈ P.ext (Rpi O K l e) := by
      rw [PhiMod.conn_xiExt]
      exact (GlobalTheory.T.breuilKisin_xiExt_mem_rigidTensor_iff O K l e a ι P (1 / (e : ℝ)) hk _).2 hNw
    exact P.smul_mem_Mext_of_basis (fun i => hα _ (P.phi_mem_L (P.bas_mem_M i))) (A_le_Rpi l e) h1
  refine ⟨α + β, fun m hm => ?_⟩
  have hv := hL _ (hβ m hm)
  rw [PhiMod.conn_smul, smul_add, smul_smul, smul_smul, ← pow_add] at hv
  have h2 : (E K l e ^ α * N K (E K l e ^ β)) • m ∈ P.Man :=
    P.smul_mem_Man (mul_mem (pow_mem (E_mem l e _) α) (N_mem (derivative_mem_R l (pow_mem (E_mem l e _) β))))
      (P.M_le_Man hm)
  have h3 : E K l e ^ (α + β) • P.conn m ∈ P.Man := by
    have := sub_mem hv h2
    rwa [add_sub_cancel_left] at this
  rw [PhiMod.EN_apply, smul_comm]
  exact P.smul_mem_Man (E_mem l e _) h3
end GlobalTheory.BK
