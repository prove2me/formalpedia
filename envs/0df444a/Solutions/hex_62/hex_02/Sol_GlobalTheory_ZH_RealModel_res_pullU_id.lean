-- Prove2me | solution 1 for GlobalTheory.ZH.RealModel.res_pullU_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:34:39.575799+00:00
-- url     : https://prove2.me/submissions/6b70914a-ced1-4e0d-832a-85abf929ca9b

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.RealModel
open Inh
namespace GlobalTheory.ZH.RealModel
theorem _root_.solution {X : Scheme.{0}} (f : X ⟶ X) (hf : f = 𝟙 X) {U V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (h' : V ≤ U)
    (u : Γ(X, U)ˣ) : res h (pullU f U u) = res h' u := by
  subst hf; rfl
end GlobalTheory.ZH.RealModel
