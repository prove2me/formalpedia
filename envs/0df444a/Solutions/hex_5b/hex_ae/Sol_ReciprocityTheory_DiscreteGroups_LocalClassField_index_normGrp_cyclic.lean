-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.index_normGrp_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:49:45.076418+00:00
-- url     : https://prove2.me/submissions/103b2acb-140a-43d6-a389-2d33909cd39b

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Theorems.hex_fb.hex_d8.Thm_ReciprocityTheory_Coh_CompatibleChartOperations_mk_eq_zero_iff
import Theorems.hex_da.hex_05.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_mk_eq_zero_iff
import Theorems.hex_08.hex_b2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_mem_ker_dHom_iff
import Theorems.hex_04.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_mk_eq_zero_iff
import Theorems.hex_d5.hex_7d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_nHom_apply
import Theorems.hex_d6.hex_44.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_exists_ofK_eq
import Theorems.hex_4b.hex_07.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_kToLayer_rho
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_mem_normGrp_iff_layer
import Theorems.hex_06.hex_0c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_H0hat_layer
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_1d.hex_bf.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layer_invariant_iff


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
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) [(subG p K L).Normal] (g₀ : GalLK p K L)
    (hg : ∀ g, g ∈ Subgroup.zpowers g₀) : (normGrp p K L).index = degLK p K L := by
  have hF := finite_GalLK (K := K) hL
  let _ : Fintype (GalLK p K L) := Fintype.ofFinite _
  rw [← card_H0hat_layer hK hL h g₀ hg]
  let f : Kˣ →* Multiplicative (Herbrand.TateZerothCohomology (layer p K L).rho g₀) := AddMonoidHom.toMultiplicativeRight
    ((QuotientAddGroup.mk' _).comp ((RecCyc.kToLayer p K L).codRestrict (Herbrand.dHom (layer p K L).rho g₀).ker
      (fun a => (Herbrand.mem_ker_dHom_iff _ g₀ hg _).2 (fun c => RecCyc.kToLayer_rho c a))))
  have hker : f.ker = normGrp p K L := by
    ext a
    rw [MonoidHom.mem_ker, RecCyc.mem_normGrp_iff_layer h]
    refine Iff.trans (Herbrand.mk_eq_zero_iff (D := Herbrand.dHom (layer p K L).rho g₀)
      (N := Herbrand.nHom (layer p K L).rho) _) ?_
    refine exists_congr fun y => ?_
    rw [Herbrand.nHom_apply]
    exact Iff.rfl
  have hsurj : Surjective f := by
    intro x
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    obtain ⟨a, ha⟩ := RecCyc.exists_ofK_eq w.1.1
      ((layer_invariant_iff w.1).1 ((Herbrand.mem_ker_dHom_iff _ g₀ hg _).1 w.2))
    refine ⟨a, ?_⟩
    rw [← ofAdd_toAdd x, ← hw]
    exact congrArg (fun w => Multiplicative.ofAdd (QuotientAddGroup.mk w)) (Subtype.ext (Subtype.ext ha))
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv
end ReciprocityTheory.DiscreteGroups.LocalClassField
