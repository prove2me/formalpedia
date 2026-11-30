-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_coord_ratio_7fe820c76b86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:25.043205+00:00
-- url     : https://prove2.me/submissions/ad52e42b-ab90-4e39-97c5-41b36db5d33d

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_26.hex_23.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_isMultiHomog_X_b627a882de3f
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) (k : K) (i j : ι k)
    (hj : genPt (kap O) Q ⟨k, j⟩ ≠ 0) : x ⟨k, i⟩ / x ⟨k, j⟩ ∈ locAlg x Q ∧
      rs x Q (x ⟨k, i⟩ / x ⟨k, j⟩) = genPt (kap O) Q ⟨k, i⟩ / genPt (kap O) Q ⟨k, j⟩ := by
  have hQ : red O (X ⟨k, j⟩) ∉ Q := by
    intro h
    rw [map_X, ← aeval_genPt_eq_zero_iff, aeval_X] at h
    exact hj h
  have h : IsLocFrac O Q (X ⟨k, i⟩) (X ⟨k, j⟩) := ⟨_, isMultiHomog_X _, isMultiHomog_X _, hQ⟩
  have e : x ⟨k, i⟩ / x ⟨k, j⟩ = aeval x (X ⟨k, i⟩ : MRingOver O ι) / aeval x (X ⟨k, j⟩ : MRingOver O ι) := by
    rw [aeval_X, aeval_X]
  rw [e]
  refine ⟨mem_locAlg hPQ h, ?_⟩
  rw [rs_frac hPQ h, resOf, map_X, map_X, aeval_X, aeval_X]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
