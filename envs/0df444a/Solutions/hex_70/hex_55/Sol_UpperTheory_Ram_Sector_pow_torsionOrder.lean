-- Prove2me | solution 1 for UpperTheory.Ram.Sector.pow_torsionOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:30:31.2097+00:00
-- url     : https://prove2.me/submissions/a6ab5135-1ba3-42f8-9258-6faa955bc3cc

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
namespace UpperTheory.Ram.Sector
theorem _root_.solution {E : Type} [Field E] [NumberField E] {x : E} (h : ∃ n : ℕ, 0 < n ∧ x ^ n = 1) :
    x ^ NumberField.Units.torsionOrder E = 1 := by
  obtain ⟨n, hn, hx⟩ := h
  have hi : IsIntegral ℤ x := IsIntegral.of_pow hn (hx ▸ isIntegral_one)
  let y : NumberField.RingOfIntegers E := ⟨x, hi⟩
  have hy : y ^ n = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [show ((y ^ n : NumberField.RingOfIntegers E) : E) = x ^ n from map_pow (algebraMap _ E) y n, hx]
    rfl
  let u : (NumberField.RingOfIntegers E)ˣ := Units.ofPowEqOne y n hy hn.ne'
  have hu : u ∈ NumberField.Units.torsion E := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn, Units.ext (by simpa [u] using hy)⟩
  have h1 : (⟨u, hu⟩ : NumberField.Units.torsion E) ^ NumberField.Units.torsionOrder E = 1 := by
    unfold NumberField.Units.torsionOrder
    first | exact pow_card_eq_one' | exact pow_card_eq_one
  have h2 : u ^ NumberField.Units.torsionOrder E = 1 := by simpa using congrArg Subtype.val h1
  have h3 : y ^ NumberField.Units.torsionOrder E = 1 := by simpa [u] using congrArg Units.val h2
  have h4 := congrArg (algebraMap (NumberField.RingOfIntegers E) E) h3
  rw [map_pow, map_one] at h4
  exact h4
end UpperTheory.Ram.Sector
