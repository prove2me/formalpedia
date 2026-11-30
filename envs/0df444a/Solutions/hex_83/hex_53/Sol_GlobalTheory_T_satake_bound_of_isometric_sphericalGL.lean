-- Prove2me | solution 1 for GlobalTheory.T.satake_bound_of_isometric_sphericalGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:55.810214+00:00
-- url     : https://prove2.me/submissions/27c69db0-724b-4837-863b-1f2cadc60975

import Mathlib
import Definitions.hex_c9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeBoundOfIsometricSphericalGL
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_4d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeBoundOfIsometricSphericalGLStatement
import Theorems.hex_09.hex_6c.Thm_GlobalTheory_LatHecke_satake_bound_of_isometric_spherical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ρ : Representation ℂ (GL (Fin r) K) V) (v : V) (α : Multiset ℂ), α.card = r → (∀ g x, ‖ρ g x‖ = ‖x‖) → v ≠ 0 → (∀ g, glMap g (std O K r).1 = (std O K r).1 → ρ g v = v) → (∀ k ≤ r, ∀ s : Finset (GL (Fin r) K), Set.BijOn (fun g => glMap g (std O K r).1) s (Subtype.val '' subElem k (std O K r)) → ∑ g ∈ s, ρ g v = ((((qRes O : ℝ) ^ ((k : ℝ) * ((r : ℝ) - k) / 2) : ℝ) : ℂ) * α.esymm k) • v) → ∀ a ∈ α, ‖a‖ ≤ (qRes O : ℝ) ^ (((r : ℝ) - 1) / 2) := by
  first | exact @GlobalTheory.LatHecke.satake_bound_of_isometric_spherical | exact GlobalTheory.LatHecke.satake_bound_of_isometric_spherical | (intros; apply GlobalTheory.LatHecke.satake_bound_of_isometric_spherical <;> assumption)
end _root_.GlobalTheory.T
