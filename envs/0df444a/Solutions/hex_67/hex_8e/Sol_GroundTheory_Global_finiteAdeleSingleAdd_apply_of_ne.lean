-- Prove2me | solution 1 for GroundTheory.Global.finiteAdeleSingleAdd_apply_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:54:37.736577+00:00
-- url     : https://prove2.me/submissions/3b7eed72-f0af-411e-8d07-8b6aa6b9930b

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_a7.hex_5a.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply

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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {v u : HeightOneSpectrum (𝓞 K)} (h : u ≠ v)
    (x : v.adicCompletion K) : finiteAdeleSingleAdd v x u = 0 := by
  classical
  rw [finiteAdeleSingleAdd_apply]
  exact Pi.single_eq_of_ne h x
end GroundTheory.Global
