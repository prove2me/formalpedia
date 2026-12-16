-- Prove2me | solution 1 for GlobalTheory.AdelicLimitCompactness.smul_inAf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:21.195173+00:00
-- url     : https://prove2.me/submissions/04dc8ee4-8bd3-4d83-9655-fa083bbd8b39

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
import Theorems.hex_16.hex_09.Thm_GlobalTheory_AdelicLimitCompactness_smul_inAf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}
variable [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.AdelicLimitCompactness
theorem _root_.solution {a : AfP p} (ha : IsIntAf a) (x : D.La) : a • inAf D x ∈ LaHat D :=
  AddSubgroup.subset_closure ⟨a, x, ha, smul_inAf D a x⟩
end GlobalTheory.AdelicLimitCompactness
