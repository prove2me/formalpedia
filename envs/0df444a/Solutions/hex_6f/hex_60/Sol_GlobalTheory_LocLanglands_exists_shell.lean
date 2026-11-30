-- Prove2me | solution 1 for GlobalTheory.LocLanglands.exists_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:52:30.599467+00:00
-- url     : https://prove2.me/submissions/d7cdba11-b9db-4c23-9fc4-a3b990a55986

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_LocLanglands_exists_unit_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open scoped Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.LocLanglands
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocLanglands
theorem _root_.solution (c : kˣ) (a : ℕ) : ∃ d : kˣ, ord k d = ord k c - a := by
  obtain ⟨p, -, hp'⟩ := exists_unit_pow k a
  refine ⟨c * p⁻¹, ?_⟩
  have := ord_mul k (c * p⁻¹) p
  rw [inv_mul_cancel_right] at this
  omega
end GlobalTheory.LocLanglands
