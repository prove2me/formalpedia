-- Prove2me | solution 2 for GroundTheory.Global.summable_of_le_rationalPrimeUnder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T00:26:35.123833+00:00
-- url     : https://prove2.me/submissions/39b8cd0a-f456-47ea-babe-238442b2321b

import Mathlib
import Definitions.hex_76.hex_22.Def_GroundTheory_GlobalFields_TateThesis_DegreeOnePrimes
import Theorems.hex_ea.hex_39.Thm_GroundTheory_Global_finite_and_card_fiber_rationalPrimeUnder_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain Filter Topology Set
noncomputable section
variable {K L : Type*} [Field L] [NumberField L]
namespace GroundTheory.Global
theorem _root_.solution (g : HeightOneSpectrum (𝓞 L) → ℝ) {h : ℕ → ℝ}
    (hg : ∀ w, 0 ≤ g w) (hh0 : ∀ n, 0 ≤ h n) (hh : Summable h)
    (hgh : ∀ w, g w ≤ h (rationalPrimeUnder w)) : Summable g := by
  classical
  rw [← (Equiv.sigmaFiberEquiv (rationalPrimeUnder (L := L))).summable_iff]
  refine (summable_sigma_of_nonneg
    (f := fun x => g (Equiv.sigmaFiberEquiv (rationalPrimeUnder (L := L)) x))
    (fun _ => hg _)).mpr ⟨fun n => ?_, ?_⟩
  · have := (finite_and_card_fiber_rationalPrimeUnder_le (L := L) n).1
    exact Summable.of_finite
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => hg _) (fun n => ?_)
    (hh.mul_left ((Module.finrank ℤ (𝓞 L) : ℕ) : ℝ))
  obtain ⟨hfin, hcard⟩ := finite_and_card_fiber_rationalPrimeUnder_le (L := L) n
  let _ := Fintype.ofFinite {w : HeightOneSpectrum (𝓞 L) // rationalPrimeUnder w = n}
  rw [tsum_fintype]
  calc ∑ y : {w : HeightOneSpectrum (𝓞 L) // rationalPrimeUnder w = n},
        g (Equiv.sigmaFiberEquiv rationalPrimeUnder ⟨n, y⟩)
      ≤ ∑ _y : {w : HeightOneSpectrum (𝓞 L) // rationalPrimeUnder w = n}, h n :=
        Finset.sum_le_sum fun y _ => by
          simpa [Equiv.sigmaFiberEquiv, y.2] using hgh y.1
    _ = (Nat.card {w : HeightOneSpectrum (𝓞 L) // rationalPrimeUnder w = n} : ℝ) * h n := by
        simp [Nat.card_eq_fintype_card]
    _ ≤ (Module.finrank ℤ (𝓞 L) : ℝ) * h n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hh0 n)
end GroundTheory.Global
