-- Prove2me | solution 1 for GlobalTheory.DualGramInterp.mix_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:14:13.328019+00:00
-- url     : https://prove2.me/submissions/1f65374f-9ecb-40f9-b3c5-aaa38cba03ee

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_5c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedNormInterpolationBound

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
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualGramInterp
open Matrix
variable {k : ℕ}
namespace GlobalTheory.DualGramInterp
theorem _root_.solution (M₀ M : Matrix (Fin k) (Fin k) ℂ) (t s₀ : ℝ) (l : ℂ) (h : l * (1 - (s₀ : ℂ)) = 1 - (t : ℂ)) :
    GradedNorm.mix t M₀ M = (1 - l) • M + l • GradedNorm.mix s₀ M₀ M := by
  have ht : (t : ℂ) = 1 - l * (1 - s₀) := by rw [h]; ring
  unfold GradedNorm.mix
  push_cast
  rw [ht]
  module
end GlobalTheory.DualGramInterp
