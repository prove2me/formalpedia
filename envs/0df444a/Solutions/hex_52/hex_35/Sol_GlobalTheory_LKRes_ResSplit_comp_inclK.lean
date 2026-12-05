-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.comp_inclK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:04.499877+00:00
-- url     : https://prove2.me/submissions/b116b22b-c950-4dec-84d6-c04f72980a2d

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Theorems.hex_b6.hex_79.Thm_GlobalTheory_LKRes_ResSplit_comp_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem solution {f : ℕ} (hq : qK p K = p ^ f) (r i : ℕ) (a : K) :
    ((comp p K hq r i (inclK p K r a) : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) = a := by
  have h : inclK p K r a = (a ⊗ₜ[ℚ_[p]] (1 : Qr p r) : K ⊗[ℚ_[p]] Qr p r) := rfl
  rw [h, comp_tmul, IntermediateField.coe_one, map_one, mul_one]
