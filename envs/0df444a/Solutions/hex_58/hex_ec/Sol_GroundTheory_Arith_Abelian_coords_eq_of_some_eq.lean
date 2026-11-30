-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.coords_eq_of_some_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:16.19695+00:00
-- url     : https://prove2.me/submissions/9592c871-c885-4be3-8298-142cb51f74a6

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
omit [IsFractionRing 𝒪 K]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {x y x' y' : 𝒪} {h : (curveK K W).Nonsingular (ι x) (ι y)}
    {h' : (curveK K W).Nonsingular (ι x') (ι y')} [IsFractionRing 𝒪 K]
    (e : (Point.some _ _ h : (curveK K W).Point) = Point.some _ _ h') : x = x' ∧ y = y' := by
  rw [Point.some.injEq] at e
  exact ⟨IsFractionRing.injective 𝒪 K e.1, IsFractionRing.injective 𝒪 K e.2⟩
end GroundTheory.Arith.Abelian
