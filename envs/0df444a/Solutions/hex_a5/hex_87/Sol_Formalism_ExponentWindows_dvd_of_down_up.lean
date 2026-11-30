-- Prove2me | solution 1 for Formalism.ExponentWindows.dvd_of_down_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:37:17.173428+00:00
-- url     : https://prove2.me/submissions/007f6e95-22f2-4cde-b639-1f5f2b6f9ef1

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_a2.hex_ad.Thm_Formalism_ExponentWindows_sub_unit_X_pow_mem
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul
import Theorems.hex_37.hex_d9.Thm_Formalism_NOK_dUDeg_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {ℓ s₀ s₁ b₀ b₁ : ℕ} (h01 : s₀ < s₁)
    (hb : b₀ < ℓ * b₁) {p₀ p₁ : PowerSeries O} (h₀ : UnitDist ϖ (ℓ ^ s₀) p₀)
    (h₁ : UnitDist ϖ (ℓ ^ s₁) p₁) (c : O) (k : ℕ) (w : PowerSeries O)
    (hw : PowerSeries.C (ϖ ^ k) * w - p₀ ^ b₀ * PowerSeries.C c ∈ Ideal.span {p₁ ^ b₁}) :
    ϖ ^ k ∣ c := by
  by_contra hnd
  have hc0 : c ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
  obtain ⟨e, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  have hek : e < k := by
    by_contra hle
    replace hle : k ≤ e := by omega
    exact hnd ((pow_dvd_pow ϖ hle).mul_left _)
  obtain ⟨t, rfl⟩ : ∃ t, k = e + (t + 1) := ⟨k - e - 1, by omega⟩
  have e1 : PowerSeries.C (ϖ ^ (e + (t + 1))) * w - p₀ ^ b₀ * PowerSeries.C (↑u * ϖ ^ e) =
      PowerSeries.C (ϖ ^ e) *
        (PowerSeries.C (ϖ ^ t) * PowerSeries.C ϖ * w - PowerSeries.C (↑u : O) * p₀ ^ b₀) := by
    rw [pow_add, pow_succ, map_mul, map_mul, map_mul]; ring
  rw [e1] at hw
  have h3 := mem_span_pow_of_uniformizer_mul O ϖ hϖ _ p₁ h₁ b₁ e _ hw
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp h3
  obtain ⟨v₀, hv₀, hp₀⟩ := sub_unit_X_pow_mem h₀
  obtain ⟨v₁, hv₁, hp₁⟩ := sub_unit_X_pow_mem h₁
  apply Formalism.NOK.dUDeg_proof O ϖ hϖ.prime ℓ p₀ p₁ v₀ v₁ (PowerSeries.C (↑u : O)) s₀ s₁ b₀ b₁
    h01 hb hv₀ hv₁ (u.isUnit.map PowerSeries.C) hp₀ hp₁
  rw [Ideal.mem_span_pair]
  exact ⟨PowerSeries.C (ϖ ^ t) * w, -m, by linear_combination -hm⟩
end Formalism.ExponentWindows
