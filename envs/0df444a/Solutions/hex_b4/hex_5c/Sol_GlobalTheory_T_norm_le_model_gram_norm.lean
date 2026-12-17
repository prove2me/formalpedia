-- Prove2me | solution 1 for GlobalTheory.T.norm_le_model_gram_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:24.537161+00:00
-- url     : https://prove2.me/submissions/2fd05612-d924-4bb0-be75-6e7a8c4ff064

import Mathlib
import Definitions.hex_4d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNorm
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_a2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeModelGramNormStatement
import Theorems.hex_63.hex_b6.Thm_GlobalTheory_CurvInterp_norm_le_gnorm_modelGram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e m : ℕ) (σ : Fin m → Option (Fin e)) (z : Fin e → ℂ), z ∈ punct σ (1 / 2) → ∀ ξ : Fin e → ℂ, ‖ξ‖ ≤ GlobalTheory.HermFrame.gnorm (modelGram σ z) ξ := by
  first | exact @GlobalTheory.CurvInterp.norm_le_gnorm_modelGram | exact GlobalTheory.CurvInterp.norm_le_gnorm_modelGram | (intros; apply GlobalTheory.CurvInterp.norm_le_gnorm_modelGram <;> assumption)
end _root_.GlobalTheory.T
