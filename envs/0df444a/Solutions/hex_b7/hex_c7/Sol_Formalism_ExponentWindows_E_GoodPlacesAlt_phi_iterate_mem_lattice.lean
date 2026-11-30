-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.phi_iterate_mem_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:43.011138+00:00
-- url     : https://prove2.me/submissions/4fdf199e-61af-4dad-81a3-9bca412b0fe3

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a5.hex_26.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_p_zero
import Theorems.hex_5e.hex_11.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___prod_p_0839b6e61ed4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {c : ZMod n} {j G : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ j → L.P5M (c + (k : ZMod n)) G) (k : ℕ) (hk : k ≤ j) {v : V}
    (hv : v ∈ L.N c) :
    (∏ s ∈ Finset.range k, B.p s ^ G) • L.phiIt c k v ∈ L.N (c + (k : ZMod n)) := by
  induction k with
  | zero => simpa [Lat.phiIt] using hv
  | succ k ih =>
    have ih' := ih (by omega)
    have e : c + ((k + 1 : ℕ) : ZMod n) - 1 = c + (k : ZMod n) := by
      push_cast
      ring
    have h5 := h (k + 1) (by omega) hk ((∏ s ∈ Finset.range k, B.p s ^ G) • L.phiIt c k v)
      (by rw [e]; exact ih')
    rw [L.φ_semi, φ_prod_p, smul_smul] at h5
    rw [Finset.prod_range_succ', p_zero, mul_comm]
    exact h5
end Formalism.ExponentWindows.E.GoodPlacesAlt
