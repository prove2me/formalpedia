-- Prove2me | solution 1 for GlobalTheory.T.different_ideal_p_adic_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:36.469478+00:00
-- url     : https://prove2.me/submissions/df753359-3882-47fd-8770-c3f5edaf3cb2

import Mathlib
import Definitions.hex_fb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealPAdicNorm
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealPAdicNormStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2c.hex_1a.Thm_GlobalTheory_DiffGenNorm_exists_diffGens_norm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsGalois ℚ E → ∃ (m : ℕ) (d : Fin m → 𝓞 E), (∃ n : ℕ, n ≠ 0 ∧ (n : 𝓞 E) ∈ Ideal.span (Set.range d)) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 E →+* ↥(intO ℂ_[p])), ‖fun k => ((φ (d k) : ↥(intO ℂ_[p])) : ℂ_[p])‖ = (p : ℝ) ^ (-vDiff E p) := by
  first | exact @GlobalTheory.DiffGenNorm.exists_diffGens_norm | exact GlobalTheory.DiffGenNorm.exists_diffGens_norm | (intros; apply GlobalTheory.DiffGenNorm.exists_diffGens_norm <;> assumption)
end _root_.GlobalTheory.T
