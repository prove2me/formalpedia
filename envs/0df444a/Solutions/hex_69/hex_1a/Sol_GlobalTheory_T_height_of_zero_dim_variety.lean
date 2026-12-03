-- Prove2me | solution 1 for GlobalTheory.T.height_of_zero_dim_variety
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:42:15.741494+00:00
-- url     : https://prove2.me/submissions/261497aa-decc-47e6-8532-ad75c23a4e76

import Mathlib
import Definitions.hex_7e.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVariety
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Theorems.hex_d8.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Ht_height_eq_intersection_number


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (II : IntersectionSystem), IsIntersectionSystem II → ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (w : (Σ k, ι k) → L), W = mCoordIdeal w ∧ w ∈ ptsOver L W ∧ ∀ A : HermLine ι, IsSmoothHerm A → II K ι W 1 ![A] / (degC W : ℝ) = lineHt A L w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Ht.height_eq_intersection_number | exact GlobalTheory.CompanionTheory.Ar.Ht.height_eq_intersection_number | (intros; apply GlobalTheory.CompanionTheory.Ar.Ht.height_eq_intersection_number <;> assumption)
end _root_.GlobalTheory.T
