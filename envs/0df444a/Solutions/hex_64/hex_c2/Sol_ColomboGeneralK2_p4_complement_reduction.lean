-- Prove2me | solution 1 for ColomboGeneralK2.p4_complement_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:41.460787+00:00
-- url     : https://prove2.me/submissions/44019e0f-93c7-4a84-912f-e78b734237b2

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Theorems.hex_45.hex_79.Thm_ColomboGeneralK2_recursivePf_two_eq_pfFour
import Theorems.hex_aa.hex_21.Thm_ColomboGeneralK2_sum_powersetCard_compl
import Theorems.hex_e1.hex_c7.Thm_ColomboGeneralK2_totalWeight_mul_invWeight_compl
import Theorems.hex_2a.hex_5d.Thm_ColomboGeneralK2_recursivePf_pullback_fin


set_option autoImplicit true
open ColomboGeneralK2
variable {K : Type*} [Field K]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (X : Fin (m + 2) → Fin (2 * m) → Fin 2 → K)
    (Y : Fin (m + 2) → Fin 4 → Fin 2 → K)
    (w : Fin (m + 2) → K) (hw : ∀ t, w t ≠ 0) (V : K)
    (hcompl : ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      selectedPairDetFinset X S = V * selectedPairDetFinset (m := 2) Y Sᶜ) :
    recursivePf m (pullbackFinset X w Finset.univ) =
      V * (∏ t, w t) *
        pfFour (pullbackFinset (m := 2) Y (fun t ↦ (w t)⁻¹) Finset.univ) := by
  rw [recursivePf_pullback_fin]
  have hY :
      pfFour (pullbackFinset (m := 2) Y (fun t ↦ (w t)⁻¹) Finset.univ) =
        ∑ T ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard 2,
          (∏ t ∈ T, (w t)⁻¹) * selectedPairDetFinset (m := 2) Y T := by
    rw [← recursivePf_two_eq_pfFour]
    exact recursivePf_pullback_fin (m := 2) Y (fun t ↦ (w t)⁻¹)
  rw [hY]
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
        (∏ t ∈ S, w t) * selectedPairDetFinset X S) =
      ∑ T ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard 2,
        V * (∏ t, w t) *
          ((∏ t ∈ T, (w t)⁻¹) * selectedPairDetFinset (m := 2) Y T) := by
      apply sum_powersetCard_compl
      intro S hS
      rw [hcompl S hS]
      rw [← totalWeight_mul_invWeight_compl w hw S]
      ring
    _ = V * (∏ t, w t) *
        (∑ T ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard 2,
          (∏ t ∈ T, (w t)⁻¹) * selectedPairDetFinset (m := 2) Y T) := by
      rw [Finset.mul_sum]
end ColomboGeneralK2
