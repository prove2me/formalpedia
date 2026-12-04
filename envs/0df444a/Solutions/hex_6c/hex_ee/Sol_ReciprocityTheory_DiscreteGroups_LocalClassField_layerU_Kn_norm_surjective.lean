-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.layerU_Kn_norm_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:25.654204+00:00
-- url     : https://prove2.me/submissions/7635de9e-f0a5-465d-bf82-4c19a29c64ab

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_fe.hex_05.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrand
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Theorems.hex_1c.hex_73.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_frob_sub_eq_of_sum_eq_zero_layerU
import Theorems.hex_da.hex_05.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_mk_eq_zero_iff
import Theorems.hex_d0.hex_88.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_h_eq_card_H0hat
import Theorems.hex_08.hex_b2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_mem_ker_dHom_iff
import Theorems.hex_dc.hex_c7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_mk_eq_mk_iff
import Theorems.hex_04.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_mk_eq_zero_iff
import Theorems.hex_d5.hex_7d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_nHom_apply
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn
import Theorems.hex_10.hex_92.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_herbrand_layerU
import Theorems.hex_e7.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_zpowers_frobLK_Kn
import Theorems.hex_95.hex_26.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mk_eq_mk_iff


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
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n)
    [Fintype (GalLK p K (Kn p K n))] (u : (layerU p K (Kn p K n)).V)
    (hu : ∀ g, (layerU p K (Kn p K n)).rho g u = u) :
    ∃ w, ∑ g, (layerU p K (Kn p K n)).rho g w = u := by
  have hL := finiteDimensional_Kn p K hK hn
  have hKL : K ≤ Kn p K n := le_sup_left
  have hg := mem_zpowers_frobLK_Kn hK hn
  obtain ⟨hfin, h1⟩ := herbrand_layerU hK hL hKL _ hg
  have : Subsingleton (Herbrand.H1 (layerU p K (Kn p K n)).rho (frobLK p K (Kn p K n))) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [Herbrand.mk_eq_mk_iff]
    have hxy : ∑ g, (layerU p K (Kn p K n)).rho g ((x : (layerU p K (Kn p K n)).V) - y) = 0 := by
      rw [← Herbrand.nHom_apply, map_sub]
      rw [show Herbrand.nHom (layerU p K (Kn p K n)).rho x = 0 from x.2,
        show Herbrand.nHom (layerU p K (Kn p K n)).rho y = 0 from y.2, sub_zero]
    obtain ⟨w, hw⟩ := exists_frob_sub_eq_of_sum_eq_zero_layerU hK hn _ hxy
    exact ⟨w, hw⟩
  rw [Herbrand.h_eq_card_H0hat] at h1
  have h2 : Nat.card (Herbrand.TateZerothCohomology (layerU p K (Kn p K n)).rho (frobLK p K (Kn p K n))) = 1 := by
    exact_mod_cast h1
  have := hfin.1
  have h3 := (Nat.card_eq_one_iff_unique.1 h2).1
  have hk : u ∈ (Herbrand.dHom (layerU p K (Kn p K n)).rho (frobLK p K (Kn p K n))).ker :=
    (Herbrand.mem_ker_dHom_iff _ _ hg u).2 hu
  have h4 := (Herbrand.mk_eq_zero_iff (N := Herbrand.nHom (layerU p K (Kn p K n)).rho) ⟨u, hk⟩).1
    (Subsingleton.elim _ _)
  obtain ⟨w, hw⟩ := h4
  exact ⟨w, by rw [← Herbrand.nHom_apply]; exact hw⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
