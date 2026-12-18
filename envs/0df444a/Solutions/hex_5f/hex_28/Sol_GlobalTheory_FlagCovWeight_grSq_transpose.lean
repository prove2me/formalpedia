-- Prove2me | solution 1 for GlobalTheory.FlagCovWeight.grSq_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T21:47:17.903497+00:00
-- url     : https://prove2.me/submissions/da76a235-1ddb-4560-83af-da5edc0308b4

import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleGenericFibreData
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_5b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetQuotGramRe
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricSetup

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCovWeight
open GlobalTheory.GradedNorm GlobalTheory.FlagCovDivCore Matrix
namespace GlobalTheory.FlagCovWeight
theorem _root_.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) : grSq Mᵀ i = grSq M i := by
  have e (k) : ReciprocityTheory.ChartRestriction.G.FD.lminor Mᵀ k = ReciprocityTheory.ChartRestriction.G.FD.lminor M k := det_transpose _
  rw [grSq, grSq, e, e]
end GlobalTheory.FlagCovWeight
