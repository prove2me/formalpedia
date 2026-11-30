-- Prove2me | solution 1 for GroundTheory.Global.finiteAdeleSingleAdd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:14.643765+00:00
-- url     : https://prove2.me/submissions/5053e719-be20-4829-86bc-b811910a7112

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (w : v.adicCompletion K)
    (y : 𝔸ᶠ[K]) : finiteAdeleSingleAdd v w * y = finiteAdeleSingleAdd v (w * y v) := by
  refine Subtype.ext (funext fun u ↦ ?_)
  change finiteAdeleSingleAdd v w u * y u = finiteAdeleSingleAdd v (w * y v) u
  rcases eq_or_ne u v with rfl | hu
  · rw [finiteAdeleSingleAdd_apply_self, finiteAdeleSingleAdd_apply_self]
  · rw [finiteAdeleSingleAdd_apply_of_ne hu, finiteAdeleSingleAdd_apply_of_ne hu, zero_mul]
end GroundTheory.Global
