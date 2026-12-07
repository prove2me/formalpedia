-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_not_mem_UKi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:10.629068+00:00
-- url     : https://prove2.me/submissions/cd42d067-a2eb-4013-a88b-3e769bc8ac9c

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_11.hex_e4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Kummer
import Definitions.hex_15.hex_47.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BaseCase
import Definitions.hex_f2.hex_f6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceA
import Definitions.hex_79.hex_39.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceB
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Theorems.hex_cd.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eK_pos
import Theorems.hex_15.hex_ed.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_UKi_iff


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
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (a : Kˣ) (ha : a ≠ 1) : ∃ i, a ∉ UKi p K i := by
  have hε : 0 < ‖((a : K) : PadicAlgCl p) - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    exact ha (Units.ext (Subtype.ext h))
  have he : (0 : ℝ) < eK p K := by exact_mod_cast eK_pos p K hK
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hq1 : (p : ℝ) ^ (- 1 / (eK p K : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (div_neg_of_neg_of_pos (by norm_num) he)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε hq1
  refine ⟨i, fun hx => absurd (lt_of_le_of_lt ((mem_UKi_iff p K i a).1 hx).2 ?_) (lt_irrefl _)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le] at hi
  convert hi using 2
  ring
end ReciprocityTheory.DiscreteGroups.LocalClassField
