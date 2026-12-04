-- Prove2me | solution 1 for Formalism.ExponentWindows.E.lattice_filtration_second_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:40:55.596654+00:00
-- url     : https://prove2.me/submissions/c64982f9-af4b-4d31-b68c-ad4dc510c046

import Mathlib.RingTheory.PowerSeries.Basic
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_7f.hex_1c.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_ideal_smul_submodule_le
import Theorems.hex_c0.hex_b3.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_precomplete_cauchy_limit_exists
import Theorems.hex_a0.hex_7b.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_phi_maps_filtered_lattice
import Theorems.hex_42.hex_6f.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_mem_all_filtered_powers_zero
import Theorems.hex_3c.hex_67.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_power_series_smul_map_mono
import Theorems.hex_52.hex_08.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_maximal_power_smul_antitone
import Theorems.hex_d9.hex_18.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_maximal_power_zero_smul
import Theorems.hex_c8.hex_ba.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_iterate_mem_filtered_lattice
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm
import Theorems.hex_de.hex_2a.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.E
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
theorem _root_.solution : _root_.Formalism.ExponentWindows.E.FrobeniusDiffBijective := by
  intro O _ B n _ M V _ _ L h3 hq hC hX t ht

  have huniq : ∀ z : ZMod n → V, (∀ i, z i ∈ sm (PowerSeries.X ^ M) (L.N i)) → L.dφ z = 0 → z = 0 := by
    intro z hz h0
    have hfix : ∀ i, L.φ i (z (i - 1)) = z i := fun i => sub_eq_zero.1 (congrFun h0 i)
    have hk : ∀ k : ℕ, ∀ i, z i ∈ sm (PowerSeries.X ^ M) (B.mm ^ k • L.N i) := by
      intro k
      induction k with
      | zero => intro i; rw [maximal_power_zero_smul]; exact hz i
      | succ k ih =>
        intro i
        obtain ⟨w, hw, e⟩ := mem_sm.1 (ih (i - 1))
        rw [← hfix i, ← e]
        exact phi_maps_filtered_lattice L h3 hq i k hw
    funext i
    exact mem_all_filtered_powers_zero L hC hX i M (fun k => hk k i)

  have hit := iterate_mem_filtered_lattice L h3 hq ht
  choose w hw hwe using fun (k : ℕ) (i : ZMod n) => mem_sm.1 (hit k i)
  have hlim : ∀ i, ∃ y ∈ L.N i, ∀ K, (∑ k ∈ Finset.range K, w k i) - y ∈ B.mm ^ K • L.N i := by
    intro i
    have : IsAdicComplete B.mm (L.N i) := hC i
    apply precomplete_cauchy_limit_exists B.mm (L.N i)
    · intro K
      exact Submodule.sum_mem _ (fun k _ => ideal_smul_submodule_le _ _ (hw k i))
    · intro m n' hmn
      rw [← neg_sub, ← Finset.sum_sdiff (Finset.range_subset_range.2 hmn), add_sub_cancel_right]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro k hk
      have hmk : m ≤ k := by
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
        exact hk.2
      exact maximal_power_smul_antitone L i hmk (hw k i)
  choose y hy hyK using hlim
  have hex : L.dφ (fun i => -((PowerSeries.X : PowerSeries O) ^ M • y i)) = t := by
    funext i
    rw [← sub_eq_zero]
    apply mem_all_filtered_powers_zero L hC hX i M
    intro K

    have e1 : L.φ i ((PowerSeries.X : PowerSeries O) ^ M • y (i - 1)) =
        (∑ k ∈ Finset.range K, f1bIt L t (k + 1) i) -
          L.φ i ((PowerSeries.X : PowerSeries O) ^ M • ((∑ k ∈ Finset.range K, w k (i - 1)) - y (i - 1))) := by
      rw [smul_sub, map_sub, Finset.smul_sum, map_sum]
      simp only [hwe]
      simp [f1bIt]
    have e2 : (PowerSeries.X : PowerSeries O) ^ M • y i = (∑ k ∈ Finset.range K, f1bIt L t k i) -
        (PowerSeries.X : PowerSeries O) ^ M • ((∑ k ∈ Finset.range K, w k i) - y i) := by
      rw [smul_sub, Finset.smul_sum]
      simp only [hwe]
      abel
    have e3 : (∑ k ∈ Finset.range K, f1bIt L t (k + 1) i) =
        (∑ k ∈ Finset.range K, f1bIt L t k i) + f1bIt L t K i - t i := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
      simp [f1bIt]
    have e4 : L.dφ (fun i => -((PowerSeries.X : PowerSeries O) ^ M • y i)) i - t i =
        L.φ i ((PowerSeries.X : PowerSeries O) ^ M • ((∑ k ∈ Finset.range K, w k (i - 1)) - y (i - 1))) -
          f1bIt L t K i -
          (PowerSeries.X : PowerSeries O) ^ M • ((∑ k ∈ Finset.range K, w k i) - y i) := by
      show L.φ i (-((PowerSeries.X : PowerSeries O) ^ M • y (i - 1))) - -((PowerSeries.X : PowerSeries O) ^ M • y i) - t i
        = _
      rw [map_neg, e1, e3]
      nth_rewrite 1 [e2]
      abel
    rw [e4]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ (hit K i)) (smul_mem_sm _ (hyK i K))
    exact power_series_smul_map_mono (maximal_power_smul_antitone L i (Nat.le_succ K)) (phi_maps_filtered_lattice L h3 hq i K (hyK (i - 1) K))
  refine ⟨fun i => -((PowerSeries.X : PowerSeries O) ^ M • y i), ⟨fun i => ?_, hex⟩, ?_⟩
  · exact Submodule.neg_mem _ (smul_mem_sm _ (hy i))
  · rintro z ⟨hz, hzt⟩
    rw [← sub_eq_zero]
    apply huniq
    · intro i
      exact Submodule.sub_mem _ (hz i) (Submodule.neg_mem _ (smul_mem_sm _ (hy i)))
    · rw [dφ_sub, hzt, hex, sub_self]
end Formalism.ExponentWindows.E
