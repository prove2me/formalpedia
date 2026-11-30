-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.cls_layer_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:10:51.489296+00:00
-- url     : https://prove2.me/submissions/153e440a-2e7d-4581-9cf4-8a23badbad0d

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Theorems.hex_3b.hex_10.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cyclic_of_char
import Theorems.hex_7a.hex_d4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_defect_mem_B_iff
import Theorems.hex_4b.hex_07.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_kToLayer_rho
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_mem_normGrp_iff_layer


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
namespace RecCyc
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (a : Kˣ) (χ : charGrp (GK p K))
    (hχ : ∀ g, χ.1 (Additive.ofMul g) = 0 ↔ g ∈ subG p K L) [(subG p K L).Normal] [Fintype (GalLK p K L)]
    [DiscreteTopology (GalLK p K L)] (tb : GalLK p K L → ℚ)
    (htχ : ∀ g : GK p K, (QuotientAddGroup.mk (tb (QuotientGroup.mk g)) : QZ) = χ.1 (Additive.ofMul g))
    (mb : (Fin 2 → GalLK p K L) → ℤ) (hmb : ∀ q, (mb q : ℚ) = tb (q 0) + tb (q 1) - tb (q 0 * q 1))
    (z : (layer p K L).coch.X 2) (hza : ∀ q, z.1 q = mb q • RecCyc.kToLayer p K L (Additive.ofMul a)) :
    z ∈ (layer p K L).coch.B 2 ↔ a ∈ normGrp p K L := by
  obtain ⟨g₀, hg⟩ := cyclic_of_char hL χ hχ
  rw [RecCyc.mem_normGrp_iff_layer h]
  refine RecCyc.defect_mem_B_iff (layer p K L) hmb _ (fun g => RecCyc.kToLayer_rho g _) z hza g₀ hg ?_
  rintro e ⟨j, hj⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g₀
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← hχ, ofMul_pow, map_nsmul, ← htχ]
  show (QuotientAddGroup.mk (e • tb (QuotientGroup.mk σ)) : QZ) = 0
  rw [nsmul_eq_mul, hj, QuotientAddGroup.eq_zero_iff]
  exact ⟨j, rfl⟩
end RecCyc
end ReciprocityTheory.DiscreteGroups.LocalClassField
