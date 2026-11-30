-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.hom_scale_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:43:08.130333+00:00
-- url     : https://prove2.me/submissions/129581dd-5af9-41c7-ba35-30bd811dc0f5

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_2a.hex_d5.Thm_Formalism_MainNotions_G_Joints_hom_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {R B σ : Type*} [CommRing R] [CommRing B] (φ ψ : MvPolynomial σ R →+* B) (u : B) (e : σ → ℕ)
    (hC : ∀ r, φ (C r) = ψ (C r)) (hX : ∀ v, φ (X v) = u ^ e v * ψ (X v)) (F : MvPolynomial σ R) (D : ℕ)
    (hD : ∀ m ∈ F.support, ∑ v ∈ m.support, e v * m v = D) : φ F = u ^ D * ψ F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm => by rw [hom_scale φ ψ u e hC hX, hD m hm]
end Formalism.MainNotions.G.Joints
