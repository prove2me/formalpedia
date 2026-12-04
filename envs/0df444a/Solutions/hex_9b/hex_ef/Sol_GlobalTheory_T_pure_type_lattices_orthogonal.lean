-- Prove2me | solution 1 for GlobalTheory.T.pure_type_lattices_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:04:28.962361+00:00
-- url     : https://prove2.me/submissions/2f2c3b90-87ec-478a-80cc-e89d34c91385

import Mathlib
import Definitions.hex_fc.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonal
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
import Theorems.hex_c3.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PureOrth_sesq_eq_zero_of_opposite_pure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (P : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty P) (a b : D.La), a ∈ PureType.lat hP (sgnRt H true) → b ∈ PureType.lat hP (sgnRt H false) → sesq D a b = 0 ∧ sesq D b a = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PureOrth.sesq_eq_zero_of_opposite_pure | exact GlobalTheory.CompanionTheory.Ar.PureOrth.sesq_eq_zero_of_opposite_pure | (intros; apply GlobalTheory.CompanionTheory.Ar.PureOrth.sesq_eq_zero_of_opposite_pure <;> assumption)
end _root_.GlobalTheory.T
