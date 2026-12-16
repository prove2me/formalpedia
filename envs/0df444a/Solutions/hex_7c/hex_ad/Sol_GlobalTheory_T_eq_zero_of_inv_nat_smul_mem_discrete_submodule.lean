-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_inv_nat_smul_mem_discrete_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:11:01.086779+00:00
-- url     : https://prove2.me/submissions/781cf356-7aeb-430a-ab72-b51b0ff49392

import Mathlib
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvNatSmulMemDiscreteSubmodule
import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_80.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvNatSmulMemDiscreteSubmoduleStatement
import Theorems.hex_af.hex_49.Thm_GlobalTheory_discrete_submodule_inv_smul_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)), DiscreteTopology Λ → ∀ d : Fin g → ℂ, (∀ k : ℕ, 0 < k → (k : ℂ)⁻¹ • d ∈ Λ) → d = 0 := by
  first | exact @GlobalTheory.discrete_submodule_inv_smul_eq_zero | exact GlobalTheory.discrete_submodule_inv_smul_eq_zero | (intros; apply GlobalTheory.discrete_submodule_inv_smul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
