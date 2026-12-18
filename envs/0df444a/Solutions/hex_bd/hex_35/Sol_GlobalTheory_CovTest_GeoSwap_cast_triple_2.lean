-- Prove2me | solution 2 for GlobalTheory.CovTest.GeoSwap.cast_triple
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:01:24.861477+00:00
-- url     : https://prove2.me/submissions/248645a4-86d4-48f4-a169-c5960647a6b1

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_49.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlag
import Definitions.hex_2e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogSwapSymmetric
import Definitions.hex_d5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianMetricGrading
import Definitions.hex_31.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricShiftOfIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.GeoSwap
open HermLB
theorem _root_.solution (u v : ℤ) : (fun j => (((![u, v, 1] : Fin 3 → ℤ) j : ℤ) : ℝ)) = ![(u : ℝ), v, 1] := by
  ext j
  fin_cases j <;> simp
