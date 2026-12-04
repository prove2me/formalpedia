-- Prove2me | solution 1 for GlobalTheory.IntegralFractionLift.congr_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:55.396318+00:00
-- url     : https://prove2.me/submissions/25c399dd-f6ef-48b2-8aa5-28a87f8dd99f

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_IntegralFractionLift_exists_frac
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.IntegralFractionLift
theorem _root_.solution [Algebra.IsAlgebraic L Ω] (s : Ω →+* Ω)
    (h : ∀ b : Ω, IsIntegral (below L V) b → V.valuation (s b - b) < 1) {x : Ω} (hx : x ∈ V) :
    V.valuation (s x - x) < 1 := by
  obtain ⟨y, hy, hxy, hv⟩ := exists_frac (L := L) V hx
  have h1 := h y hy
  have h2 := h _ hxy
  have h3 : V.valuation (s y) = 1 := by
    have : s y = (s y - y) + y := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [hv]), hv]
  have h4 : (s x - x) * s y = (s (x * y) - x * y) - x * (s y - y) := by
    rw [map_mul]; ring
  have h5 : V.valuation (x * (s y - y)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hx)) h1
  have h6 := Valuation.map_sub_lt _ h2 h5
  rwa [← h4, map_mul, h3, mul_one] at h6
end GlobalTheory.IntegralFractionLift
