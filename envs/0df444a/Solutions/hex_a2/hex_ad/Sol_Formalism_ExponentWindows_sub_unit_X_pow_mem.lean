-- Prove2me | solution 1 for Formalism.ExponentWindows.sub_unit_X_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:45:58.387337+00:00
-- url     : https://prove2.me/submissions/f7502a10-b256-4d77-a827-918f5cb4d318

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_57.hex_85.Thm_Formalism_ExponentWindows_C_dvd_of_forall_dvd_coeff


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
theorem _root_.solution {ϖ : O} {n : ℕ} {p : PowerSeries O} (h : UnitDist ϖ n p) :
    ∃ v : PowerSeries O, IsUnit v ∧ p - v * PowerSeries.X ^ n ∈ Ideal.span {PowerSeries.C ϖ} := by
  obtain ⟨u, E, hu, hE, hdeg, rfl⟩ := h
  refine ⟨u, hu, ?_⟩
  have hmap := hE.map_eq_X_pow
  rw [hdeg] at hmap
  have hc : ∀ m, ϖ ∣ PowerSeries.coeff m ((E : PowerSeries O) - PowerSeries.X ^ n) := by
    intro m
    have hm : (E - Polynomial.X ^ n).coeff m ∈ Ideal.span {ϖ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, Polynomial.map_sub, hmap,
        Polynomial.map_pow, Polynomial.map_X, sub_self, Polynomial.coeff_zero]
    rw [Ideal.mem_span_singleton] at hm
    have e : ((E : PowerSeries O) - PowerSeries.X ^ n) =
        ((E - Polynomial.X ^ n : Polynomial O) : PowerSeries O) := by
      push_cast; rfl
    rw [e, Polynomial.coeff_coe]
    exact hm
  rw [Ideal.mem_span_singleton]
  have hd := C_dvd_of_forall_dvd_coeff ϖ _ hc
  have e2 : u * (E : PowerSeries O) - u * PowerSeries.X ^ n =
      u * ((E : PowerSeries O) - PowerSeries.X ^ n) := by ring
  rw [e2]
  exact Dvd.dvd.mul_left hd u
end Formalism.ExponentWindows
