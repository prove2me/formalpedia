-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_le_of_tower_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:53.810182+00:00
-- url     : https://prove2.me/submissions/7f61741d-7164-4649-bdcc-2bf2fb30c8be

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Theorems.hex_e0.hex_30.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_ofK_eq_nl
import Theorems.hex_3a.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_normGrp_iff
import Theorems.hex_0c.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_mem
import Theorems.hex_55.hex_72.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_trans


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
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {M L' : IntermediateField ℚ_[p] (PadicAlgCl p)} (hL : FiniteDimensional ℚ_[p] L)
    (hL' : FiniteDimensional ℚ_[p] L') (hKM : K ≤ M) (hML : M ≤ L) (hML' : M ≤ L')
    (h : normGrp p M L ≤ normGrp p M L') : normGrp p K L ≤ normGrp p K L' := by
  intro a ha
  obtain ⟨y, hy, hya⟩ := (mem_normGrp_iff p K L a).1 ha
  obtain ⟨b, hb⟩ := exists_ofK_eq_nl _ (normHom_mem hL hML y hy)
  obtain ⟨y', hy', hyb⟩ := (mem_normGrp_iff p M L' b).1 (h ((mem_normGrp_iff p M L b).2 ⟨y, hy, hb.symm⟩))
  refine (mem_normGrp_iff p K L' a).2 ⟨y', hy', ?_⟩
  rw [← normHom_trans hL' hKM hML' y' hy', hyb, hb, normHom_trans hL hKM hML y hy, hya]
end ReciprocityTheory.DiscreteGroups.LocalClassField
