-- Prove2me | solution 1 for GlobalTheory.RigNorm.res_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:07:23.61046+00:00
-- url     : https://prove2.me/submissions/274e0d39-d7a3-4fc3-95b8-39821db3397b

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator
import Theorems.hex_cf.hex_d8.Thm_GlobalTheory_RigNorm_val_res
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace
namespace GlobalTheory.RigNorm
theorem _root_.solution {X : Scheme.{0}} {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (u : Γ(X, U)ˣ) :
    res h₁ (res h₂ u) = res (h₁.trans h₂) u := by
  apply Units.ext
  simp only [val_res]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl
end GlobalTheory.RigNorm
