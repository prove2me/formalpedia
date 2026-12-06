-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.mulStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:45:12.330517+00:00
-- url     : https://prove2.me/submissions/da90c1f1-0e35-4a20-8348-331ccfa9800f

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
namespace GlobalTheory.HilbertSamuel.Model
theorem _root_.solution : (data G T hT β J hβ).MulStable := fun j _ w hw f hf =>
  have h : mulG G j w f ∈ lat G (j + 1) := Submodule.mem_sup_right
    (Submodule.apply_mem_map₂ ((mulG G j).restrictScalars₁₂ (𝓞 F) (𝓞 F)) hw hf)
  ⟨mulG G j w f, h, rfl⟩
end GlobalTheory.HilbertSamuel.Model
