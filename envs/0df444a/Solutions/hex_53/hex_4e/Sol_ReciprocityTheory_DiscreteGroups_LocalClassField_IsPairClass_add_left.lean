-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.IsPairClass.add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:30.399412+00:00
-- url     : https://prove2.me/submissions/83eb83e4-6371-47f2-8795-077798c5694d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_c7.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique_of_inv
import Theorems.hex_93.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_defect_cocycle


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
namespace IsPairClass
theorem _root_.solution {a b : (kbarT p K).V} (hb : ∀ g, (kbarT p K).rho g b = b) {χ : charGrp (GK p K)}
    {c c' : Br p K} (h : IsPairClass p K a χ c) (h' : IsPairClass p K b χ c') :
    IsPairClass p K (a + b) χ (c + c') := by
  obtain ⟨t, m, z, hz, ht, htχ, hm, hzv, rfl⟩ := h
  obtain ⟨z', hz', hzv'⟩ := exists_defect_cocycle (kbarT p K) hb ht hm
  have e : c' = (kbarT p K).coch.cls 2 z' hz' :=
    IsPairClass.unique_of_inv hb h' ⟨t, m, z', hz', ht, htχ, hm, hzv', rfl⟩
  subst e
  refine ⟨t, m, z + z', Cx.d_add_eq_zero hz hz', ht, htχ, hm, fun g => ?_, rfl⟩
  show z.1 g + z'.1 g = _
  rw [hzv, hzv', smul_add]
end IsPairClass
end ReciprocityTheory.DiscreteGroups.LocalClassField
