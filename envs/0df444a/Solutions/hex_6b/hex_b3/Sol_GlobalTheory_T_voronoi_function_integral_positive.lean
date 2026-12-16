-- Prove2me | solution 1 for GlobalTheory.T.voronoi_function_integral_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:26:45.325482+00:00
-- url     : https://prove2.me/submissions/c1193605-f893-4e79-9f52-b8302d1d83c2

import Mathlib
import Definitions.hex_f5.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFunctionIntegralPositive
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_d5.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFunctionIntegralPositiveStatement
import Theorems.hex_73.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Fan_vorFun_int_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (g q : ℕ) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank ℤ O * q ≤ g → Module.finrank O X ≤ q → (∀ β : LinearMap.BilinForm ℤ X, (∀ y, 0 ≤ β y y) → ∃ n : ℤ, (vorFun O g).evalZ β = n) ∧ ∀ β : LinearMap.BilinForm ℤ X, (∀ y z, β y z = β z y) → (∀ y, 0 ≤ β y y) → β ≠ 0 → 0 < (vorFun O g).evalZ β := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.vorFun_int_pos | exact GlobalTheory.CompanionTheory.Ar.Fan.vorFun_int_pos | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.vorFun_int_pos <;> assumption)
end _root_.GlobalTheory.T
