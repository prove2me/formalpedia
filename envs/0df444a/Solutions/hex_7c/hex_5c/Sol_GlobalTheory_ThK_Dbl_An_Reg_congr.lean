-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.Reg.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:18:55.319165+00:00
-- url     : https://prove2.me/submissions/1e274c97-be34-4b6f-be20-905d99a5d52d

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_ThK_Dbl_An_RegOn_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
theorem _root_.solution (a : Reg h g s₀) (e : g' =ᶠ[𝓝 s₀] g) : Reg h g' s₀ := by
  obtain ⟨S, hS, a⟩ := a
  have b := a.mono (Set.inter_subset_left (t := {s | g' s = g s}))
  exact ⟨_, inter_mem hS e, fun x => (b.hol x).congr fun s hs => congrFun hs.2 x, b.cont.congr fun y hy => congrFun hy.1.2 y.2,
    b.grow.imp fun _ => .imp fun _ b s hs x => by rw [hs.2]; exact b s hs x⟩
end Reg
end GlobalTheory.ThK.Dbl.An
