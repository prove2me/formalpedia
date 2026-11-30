-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.modFun_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:29:36.916782+00:00
-- url     : https://prove2.me/submissions/e368faf7-9919-4c0a-8d9f-e16dfec36d0a

import Mathlib
import Definitions.hex_ee.hex_4b.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_NContract
import Definitions.hex_d7.hex_34.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_StabilizerModularFunctionTrivial
import Theorems.hex_a6.hex_6c.Thm_CompanionTheory_D_Upq_QuotSetU_pow_mem_N
import Theorems.hex_9d.hex_0f.Thm_CompanionTheory_D_Upq_QuotSetU_isCompact_nearOne
import Theorems.hex_e9.hex_cb.Thm_CompanionTheory_D_Upq_QuotSetU_modFun_eq_one_of_bdd
import Theorems.hex_46.hex_10.Thm_CompanionTheory_D_Upq_QuotSetU_unipotent_radical_contracting
import Theorems.hex_54.hex_ee.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_n_sub_S
import Theorems.hex_5e.hex_7e.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_nilpotent_subgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
local notation "𝕄" => Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
variable {D : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → ℝ}
  (hD : UnitaryGroupMassFormula.ModProps (Sset k r z) D)
include hD
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) {m : 𝕄} (hm : m ∈ Nset k r) : D m = 1 := by
  have hVsub : {g : 𝕄 | g ∈ Sset k r z ∧ ∀ i j, ‖(g - 1) i j‖ ≤ 1} ⊆ Sset k r z :=
    fun x hx => hx.1
  obtain ⟨M, hM⟩ := hD.2.2.2 _ hVsub (isCompact_nearOne hz hT)
  have key : ∀ x : 𝕄, x ∈ Nset k r → D x ≤ M := by
    intro x hx
    obtain ⟨c, hcu, hcn, hcb⟩ := unipotent_radical_contracting k r z hz x hx 1 one_pos
    have hxS : x ∈ Sset k r z := SW.n_sub_S hx
    rw [← hD.2.2.1 c hcu hcn x hxS]
    exact hM _ ⟨(hcn x).2 hxS, hcb⟩
  have hmi : m⁻¹ ∈ Nset k r := (nilpotent_subgroup k r).2.2 m hm
  exact modFun_eq_one_of_bdd hD (SW.n_sub_S hm) (SW.n_sub_S hmi)
    ⟨M, fun p => key _ (pow_mem_N hm p)⟩ ⟨M, fun p => key _ (pow_mem_N hmi p)⟩
end CompanionTheory.D.Upq.QuotSetU
