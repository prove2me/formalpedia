-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:46.119056+00:00
-- url     : https://prove2.me/submissions/421ca830-830c-4529-b03f-2b9b881debb0

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Theorems.hex_5e.hex_ad.Thm_GroundTheory_Global_infiniteTrace_mul
import Theorems.hex_c0.hex_de.Thm_GroundTheory_Global_adelicChar_infinite
import Theorems.hex_3d.hex_62.Thm_GroundTheory_Global_finiteAdelicChar_apply
import Theorems.hex_48.hex_6c.Thm_GroundTheory_Global_infiniteAdeleInl_add_finiteAdeleInr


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
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x y : 𝔸[K]) :
    (adelicChar K (x * y) : ℂ) =
      (𝐞 (-mixedTraceForm K (homeomorphMixedSpace K x.1) (homeomorphMixedSpace K y.1)) : ℂ) *
        (finiteAdelicChar K (x.2 * y.2) : ℂ) := by
  have hxy : x * y = infiniteAdeleInl (x.1 * y.1) + finiteAdeleInr (x.2 * y.2) :=
    (infiniteAdeleInl_add_finiteAdeleInr (x * y)).symm
  have hinf : adelicChar K (infiniteAdeleInl (x.1 * y.1)) = 𝐞 (-infiniteTrace K (x.1 * y.1)) :=
    adelicChar_infinite _
  rw [hxy, AddChar.map_add_eq_mul, Circle.coe_mul, hinf, infiniteTrace_mul, finiteAdelicChar_apply]
end GroundTheory.Global
