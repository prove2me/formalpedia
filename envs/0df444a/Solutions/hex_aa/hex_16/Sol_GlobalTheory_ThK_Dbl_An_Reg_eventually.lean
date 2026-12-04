-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.Reg.eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:19:31.816371+00:00
-- url     : https://prove2.me/submissions/3668dfbd-d726-4169-b94a-37f4c90d71fe

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_ThK_Dbl_An_RegOn_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
namespace GlobalTheory.ThK.Dbl.An
namespace Reg
theorem _root_.solution (a : Reg h g s₀) : ∀ᶠ s in 𝓝 s₀, Reg h g s :=
  let ⟨S, hS, a⟩ := a
  (eventually_mem_nhds_iff.2 hS).mono fun _ hs => ⟨S, hs, a⟩
end Reg
end GlobalTheory.ThK.Dbl.An
