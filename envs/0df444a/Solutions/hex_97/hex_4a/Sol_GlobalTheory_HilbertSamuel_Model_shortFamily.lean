-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.shortFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:59.194496+00:00
-- url     : https://prove2.me/submissions/33699550-61a7-4de3-b510-c2771c2f5a9a

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_18.hex_61.Thm_GlobalTheory_HermTools_nrm_ofBasis
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (j : ℕ) : (data G T hT β J hβ).ShortFamily j 1 :=
  have e := (data G T hT β J hβ).latRank_M j
  ⟨Module.finBasis F (G.global j) ∘ Fin.cast e, fun _ => basis_mem_lat G j _,
    (Module.finBasis F (G.global j)).linearIndependent.comp _ (Fin.cast_injective e),
    fun _ σ => (nrm_ofBasis _ σ _).le⟩
end GlobalTheory.HilbertSamuel.Model
