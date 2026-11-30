-- Prove2me | solution 1 for GroundTheory.Global.ideleModule_rpow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:53.407075+00:00
-- url     : https://prove2.me/submissions/3f66cfac-4313-41f7-bf77-18f0d36ae8c0

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (x : IdeleGroup K) (σ : ℝ) :
    (ideleModule K x : ℝ) ^ σ = (∏ w, ‖((toInfinite K x : (InfiniteAdeleRing K)ˣ) :
      InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) * finiteModule (ofFinite (toFinite K x)) ^ σ := by
  rw [ideleModule_apply, Real.mul_rpow (infiniteModule_pos x).le (finiteModule_pos x).le,
    infiniteModule, ← Real.finsetProd_rpow _ _ (fun w _ ↦ by positivity)]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  rfl
end GroundTheory.Global
