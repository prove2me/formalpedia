-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:50.04982+00:00
-- url     : https://prove2.me/submissions/d4c05882-359f-4391-bc83-1681c18f4f7a

import Theorems.hex_c4.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_mul
import Theorems.hex_52.hex_51.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_one
import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem solution (a : Kˣ) (n : ℕ) (χ : charGrp (GK p K)) : pairK p K (a ^ n) χ = n • pairK p K a χ := by
  induction n with
  | zero => simp only [pow_zero, pairK_one, zero_nsmul]
  | succ n ih => simp only [pow_succ, pairK_mul, ih, succ_nsmul]
