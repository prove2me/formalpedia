-- Prove2me | solution 1 for GroundTheory.Global.continuous_finiteAdelicChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:57.033979+00:00
-- url     : https://prove2.me/submissions/0986c50e-d069-4bd8-abda-d88761a19ffc

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_c4.hex_c2.Thm_GroundTheory_Global_continuous_finiteAdelicChar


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
theorem _root_.solution (y : 𝔸ᶠ[K]) :
    Continuous fun x : 𝔸ᶠ[K] ↦ (finiteAdelicChar K (x * y) : ℂ) :=
  continuous_subtype_val.comp (continuous_finiteAdelicChar.comp (continuous_mul_const y))
end GroundTheory.Global
