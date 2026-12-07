-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.res_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:43.541423+00:00
-- url     : https://prove2.me/submissions/21c60616-8676-48aa-a590-9ee62b15ec43

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_2e.hex_62.Thm_GlobalTheory_CompanionTheory_RSLift_levelIdeal_add
import Theorems.hex_f8.hex_9d.Thm_GlobalTheory_CompanionTheory_RSLift_exists_int_sub_mem
import Theorems.hex_a9.hex_df.Thm_GlobalTheory_CompanionTheory_RSLift_res_eq
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Automorphic_GL2Classical_intCast_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution {a b c d : 𝔸f} (ha : a ∈ levelIdeal N) (hb : b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ)
    (hc : c ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) (hd : d ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    res N (a * b + c * d) = res N c * res N d := by
  obtain ⟨n, hn⟩ := exists_int_sub_mem N hc
  obtain ⟨m, hm⟩ := exists_int_sub_mem N hd
  have h : a * b + c * d - ((n * m : ℤ) : 𝔸f) ∈ levelIdeal N := by
    have h1 := mul_add_mul_mem_levelIdeal hc (intCast_mem_integralFiniteAdeles m) hm hn
    have h2 := mul_mem_levelIdeal hb ha
    have := levelIdeal_add N h1 h2
    have e : c * (d - (m : 𝔸f)) + (m : 𝔸f) * (c - (n : 𝔸f)) + b * a =
      a * b + c * d - ((n * m : ℤ) : 𝔸f) := by push_cast; ring
    rwa [e] at this
  rw [res_eq h, res_eq hn, res_eq hm]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.RSLift
