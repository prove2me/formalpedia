-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuation_nonneg_iff_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:17:50.551052+00:00
-- url     : https://prove2.me/submissions/b52104e7-2c92-4caa-abcb-8e57bedcf28d

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_ed.hex_a8.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_coe_addVal
import Theorems.hex_61.hex_c5.Thm_Formalism_MainNotions_G_GLWeightTheory_ramification_index_ne_zero
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_f1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_eq_of_fraction
import Theorems.hex_e6.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_fraction_of_ne_zero
import Theorems.hex_c1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_algebraMap_eq_alt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (S : UniformizedDVR p O) (x : KK O) :
    0 ≤ vK p x ↔ ∃ o : O, x = algebraMap O (KK O) o := by
  constructor
  · intro h0
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    obtain ⟨a, b, ha, hb, hab⟩ := exists_fraction_of_ne_zero x hx
    rw [valuation_eq_of_fraction p x a b ha hb hab] at h0
    have he : (0 : ℚ) < ramE p O := by exact_mod_cast Nat.pos_of_ne_zero (ramification_index_ne_zero S)
    have h1 := WithTop.coe_nonneg.1 h0
    rw [le_div_iff₀ he, zero_mul] at h1
    have h3 : (0 : ℤ) ≤ (dvrOrderNat a : ℤ) - (dvrOrderNat b : ℤ) := by exact_mod_cast h1
    have h2 : dvrOrderNat b ≤ dvrOrderNat a := by omega
    have hdvd : b ∣ a := IsDiscreteValuationRing.addVal_le_iff_dvd.1
      (by rw [← dvr_order_coe_addVal hb, ← dvr_order_coe_addVal ha]; exact ENat.coe_le_coe.2 h2)
    obtain ⟨c, rfl⟩ := hdvd
    have hb' : algebraMap O (KK O) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).2 hb
    exact ⟨c, mul_right_cancel₀ hb' (by rw [hab, map_mul, mul_comm])⟩
  · rintro ⟨o, rfl⟩
    by_cases ho : o = 0
    · rw [ho, map_zero, valuation_zero_alt]
      exact le_top
    rw [valuation_algebraMap_eq_alt p o ho]
    exact WithTop.coe_nonneg.2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
end Formalism.MainNotions.G.GLWeightTheory
