-- Prove2me | solution 1 for GlobalTheory.DvrDeg.exists_isPullQk_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:25.788487+00:00
-- url     : https://prove2.me/submissions/abc80379-ef06-4909-84eb-905b1473dae7

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Theorems.hex_a5.hex_5b.Thm_GlobalTheory_DvrDeg_exists_qkExt_of_inverse
import Theorems.hex_fa.hex_fe.Thm_GlobalTheory_DvrDeg_exists_fracInv
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_84.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkPullExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DvrDeg
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull
attribute [local instance] Over.cartesianMonoidalCategory
variable (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
variable {V K}
namespace GlobalTheory.DvrDeg
theorem _root_.solution (hG : GlobalFnsSt) {D₀ : DegPre V} {D : DegPre K} (hD : IsPullDeg (algebraMap V K) D₀ D)
    {k : ℕ} (q' : QkPt D (FractionRing K) k) : ∃ q, IsPullQk hD q q' := by
  have hi := IsFractionRing.injective V K
  letI : Algebra (FractionRing V) (FractionRing K) := (fracMap hi).toAlgebra
  have hK : Compat (algebraMap V K) (FractionRing K) := fracMap_algebraMap hi
  obtain ⟨σ, h₁, h₂⟩ := exists_fracInv V K
  obtain ⟨q, hy, hg⟩ := qkPullExists hG V K _ D₀ D hD (FractionRing K) hK k q'
  obtain ⟨p, hp⟩ := exists_qkExt_of_inverse (F := FractionRing V) (fracMap hi) σ h₁ h₂ q
  exact ⟨p, _, hK, q, hp, hy, hg⟩
end GlobalTheory.DvrDeg
