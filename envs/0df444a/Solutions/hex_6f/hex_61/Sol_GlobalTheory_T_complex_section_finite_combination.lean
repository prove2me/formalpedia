-- Prove2me | solution 1 for GlobalTheory.T.complex_section_finite_combination
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:12:21.707227+00:00
-- url     : https://prove2.me/submissions/bbb4709d-8776-4e8d-afa8-2edd9b5aa76a

import Mathlib
import Definitions.hex_d6.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexSectionFiniteCombination
import Mathlib
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Definitions.hex_25.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexSectionFiniteCombinationStatement
import Theorems.hex_10.hex_f6.Thm_GlobalTheory_CompanionTheory_VanDescent_vanish_descent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] (Y : Scheme.{0}) (p : Y ⟶ Sp F) (σ : F →+* ℂ), LocallyOfFiniteType p → ∀ (B : ReciprocityTheory.ChartRestriction.G.Semi.LB Y), B.IsLB → ∀ (O : Y.Opens) (x : GlobalTheory.SecC p σ B), (∀ i y, y ∉ GlobalTheory.CxPts.ptsIn p σ O → GlobalTheory.SecC.val x i y = 0) → ∃ (m : ℕ) (as : Fin m → ℂ) (ss : Fin m → B.Sec), (∀ j, ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus (ss j) ≤ O) ∧ GlobalTheory.SecC.val x = ∑ j, as j • GlobalTheory.CxPts.secVal p σ (ss j) := by
  first | exact @GlobalTheory.CompanionTheory.VanDescent.vanish_descent | exact GlobalTheory.CompanionTheory.VanDescent.vanish_descent | (intros; apply GlobalTheory.CompanionTheory.VanDescent.vanish_descent <;> assumption)
