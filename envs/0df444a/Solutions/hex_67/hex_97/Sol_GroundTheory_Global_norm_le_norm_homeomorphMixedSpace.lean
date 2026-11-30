-- Prove2me | solution 1 for GroundTheory.Global.norm_le_norm_homeomorphMixedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:39.109663+00:00
-- url     : https://prove2.me/submissions/0ad5b90e-5d95-4f34-af62-445e04856b52

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Theorems.hex_e5.hex_32.Thm_GroundTheory_Global_norm_isometryEquivRealOfIsReal
import Theorems.hex_24.hex_f3.Thm_GroundTheory_Global_norm_isometryEquivComplexOfIsComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x : InfiniteAdeleRing K) (w : InfinitePlace K) :
    ‖x w‖ ≤ ‖homeomorphMixedSpace K x‖ := by
  by_cases hw : w.IsReal
  · have h1 : (homeomorphMixedSpace K x).1 ⟨w, hw⟩ = isometryEquivRealOfIsReal hw (x w) := rfl
    calc ‖x w‖ = ‖(homeomorphMixedSpace K x).1 ⟨w, hw⟩‖ := by
          rw [h1, norm_isometryEquivRealOfIsReal]
      _ ≤ ‖(homeomorphMixedSpace K x).1‖ := norm_le_pi_norm _ _
      _ ≤ ‖homeomorphMixedSpace K x‖ := norm_fst_le _
  · have hc := not_isReal_iff_isComplex.1 hw
    have h1 : (homeomorphMixedSpace K x).2 ⟨w, hc⟩ =
        isometryEquivComplexOfIsComplex hc (x w) := rfl
    calc ‖x w‖ = ‖(homeomorphMixedSpace K x).2 ⟨w, hc⟩‖ := by
          rw [h1, norm_isometryEquivComplexOfIsComplex]
      _ ≤ ‖(homeomorphMixedSpace K x).2‖ := norm_le_pi_norm _ _
      _ ≤ ‖homeomorphMixedSpace K x‖ := norm_snd_le _
end GroundTheory.Global
