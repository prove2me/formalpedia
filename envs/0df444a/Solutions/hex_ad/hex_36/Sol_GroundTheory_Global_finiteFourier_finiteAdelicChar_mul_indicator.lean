-- Prove2me | solution 1 for GroundTheory.Global.finiteFourier_finiteAdelicChar_mul_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:06.315454+00:00
-- url     : https://prove2.me/submissions/f8c439eb-42b1-45f9-b58b-221ae62b725b

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_50.hex_4a.Thm_GroundTheory_Global_integral_indicator_mul_finiteAdelicChar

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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (a : 𝔸ᶠ[K])
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (z : 𝔸ᶠ[K]) :
    finiteFourier K (fun y ↦ (finiteAdelicChar K (a * y) : ℂ) *
        (idealFiniteAdeles J : Set 𝔸ᶠ[K]).indicator 1 y) z =
      ((finiteAdeleMeasure K (idealFiniteAdeles J)).toReal : ℂ) *
        (idealFiniteAdeles (traceDualIdeal K J) : Set 𝔸ᶠ[K]).indicator 1 (a + z) := by
  rw [finiteFourier, ← integral_indicator_mul_finiteAdelicChar]
  congr 1
  funext y
  have : y * (a + z) = a * y + y * z := by ring
  rw [this, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring
end GroundTheory.Global
