-- Prove2me | solution 1 for GlobalTheory.LocLanglands.valuation_of_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:12:08.102135+00:00
-- url     : https://prove2.me/submissions/9dd6fb8a-45e4-48d3-bceb-84a0961dc64c

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Theorems.hex_29.hex_b8.Thm_GlobalTheory_LocLanglands_valuation_eq_iff_ord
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
theorem _root_.solution {c r : kˣ} {a : ℕ} (hr : ord k r = ord k c - a) :
    valuation k (c : k) = uniformizer k ^ a * valuation k (r : k) := by
  obtain ⟨p, hp, hp'⟩ := exists_unit_pow k a
  rw [← hp, ← map_mul, ← Units.val_mul, valuation_eq_iff_ord, ord_mul]; omega
end GlobalTheory.LocLanglands
