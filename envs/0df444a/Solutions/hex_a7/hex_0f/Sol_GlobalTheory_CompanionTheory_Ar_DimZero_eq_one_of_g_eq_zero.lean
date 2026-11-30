-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.DimZero.eq_one_of_g_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:20:28.861426+00:00
-- url     : https://prove2.me/submissions/05ab3e1c-e6eb-4230-b14f-b7987beac87e

import Mathlib
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_e2.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialPolarizedAbelianPointEqOne
import Theorems.hex_13.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_DimZero_isIso_hom_of_relDim_zero
import Theorems.hex_0f.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_DimZero_over_hom_eq_of_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.DimZero
namespace GlobalTheory.CompanionTheory.Ar.DimZero
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    (P : Out.PolAV (Spec (CommRingCat.of R))) (hg : P.g = 0) (z : sp (R₀ := R) R ⟶ P.A) :
    z = 1 := by
  have hd : SmoothOfRelativeDimension 0 P.A.hom := hg ▸ P.smoothDim
  haveI := isIso_hom_of_relDim_zero P.A P.isAb hd
  exact over_hom_eq_of_mono _ _
end GlobalTheory.CompanionTheory.Ar.DimZero
