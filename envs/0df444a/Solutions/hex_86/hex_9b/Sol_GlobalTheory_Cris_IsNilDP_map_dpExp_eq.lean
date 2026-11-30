-- Prove2me | solution 1 for GlobalTheory.Cris.IsNilDP.map_dpExp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:57:51.265868+00:00
-- url     : https://prove2.me/submissions/ca3dab20-e5d6-434b-91d2-a7ad50cc5479

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Theorems.hex_2a.hex_61.Thm_GlobalTheory_Cris_dpExp_eq_sum_range_of_vanish
import Theorems.hex_f3.hex_a5.Thm_GlobalTheory_Cris_IsNilDP_exists_dpow_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris
variable {B B' : Type} [CommRing B] [CommRing B'] {J : Ideal B} {J' : Ideal B'}
namespace GlobalTheory.Cris
namespace IsNilDP
theorem _root_.solution {δ : DividedPowers J} {δ' : DividedPowers J'} (h : IsNilDP δ)
    {f : B →+* B'} (hf : IsDPMorphism δ δ' f) {a : B} (ha : a ∈ J) :
    f (dpExp δ a) = dpExp δ' (f a) := by
  obtain ⟨N, hN⟩ := h.exists_dpow_eq_zero
  rw [dpExp_eq_sum_range_of_vanish δ a N fun n hn ↦ hN n hn a,
    dpExp_eq_sum_range_of_vanish δ' (f a) N fun n hn ↦ by
      rw [← hf.map_dpow ha, hN n hn a, map_zero], map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hf.map_dpow ha
end IsNilDP
end GlobalTheory.Cris
