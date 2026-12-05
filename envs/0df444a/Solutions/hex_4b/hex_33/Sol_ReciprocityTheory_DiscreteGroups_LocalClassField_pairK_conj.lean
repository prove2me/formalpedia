-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:55:29.926332+00:00
-- url     : https://prove2.me/submissions/dd25fbeb-86ea-4fa9-a5be-3a835c683b00

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c7.hex_f8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunctA
import Definitions.hex_e5.hex_b2.Def_ReciprocityTheory_GroupCohomology_InnerHolds
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Theorems.hex_4e.hex_86.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairBr_conj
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
theorem solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (σ : GK p K)
    (hσ : ∀ x ∈ L, σ x ∈ L) (b b' : Lˣ)
    (hb : ((b' : L) : PadicAlgCl p) = σ ((b : L) : PadicAlgCl p)) (χ χ' : charGrp (GK p L))
    (hχ : ∀ g g' : GK p L, resGK h g' = σ * resGK h g * σ⁻¹ →
      χ'.1 (Additive.ofMul g') = χ.1 (Additive.ofMul g)) :
    pairK p L b' χ' = pairK p L b χ := by
  unfold pairK
  rw [pairBr_conj hK hL h σ hσ b b' hb χ χ' hχ]
