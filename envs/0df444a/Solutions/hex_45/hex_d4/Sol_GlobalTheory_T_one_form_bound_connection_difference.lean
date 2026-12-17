-- Prove2me | solution 1 for GlobalTheory.T.one_form_bound_connection_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:16:00.569008+00:00
-- url     : https://prove2.me/submissions/1757071c-5b81-43ef-a905-0de9f3f0f880

import Mathlib
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifference
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_7b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifferenceStatement
import Theorems.hex_35.hex_43.Thm_GlobalTheory_CurvInterp_bound_conn_sub_curv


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
theorem _root_.solution : ∀ (e m n : ℕ) (σ : Fin m → Option (Fin e)) (ρ C : ℝ) (H₀ H : (Fin e → ℂ) → Matrix (Fin n) (Fin n) ℂ), 0 < ρ → GlobalTheory.HermFrame.IsPosFrame (Metric.ball 0 ρ) H₀ → GlobalTheory.HermFrame.OneFormBound (punct σ ρ) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (modelGram σ) (GlobalTheory.HermFrame.conn H) C → ∃ ρ' C' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ GlobalTheory.HermFrame.OneFormBound (punct σ ρ') H₀ (modelGram σ) (fun z ξ => GlobalTheory.HermFrame.conn H z ξ - GlobalTheory.HermFrame.conn H₀ z ξ) C' ∧ GlobalTheory.HermFrame.TwoFormBound (punct σ ρ') H₀ (modelGram σ) (GlobalTheory.HermFrame.curv H₀) C' := by
  first | exact @GlobalTheory.CurvInterp.bound_conn_sub_curv | exact GlobalTheory.CurvInterp.bound_conn_sub_curv | (intros; apply GlobalTheory.CurvInterp.bound_conn_sub_curv <;> assumption)
end _root_.GlobalTheory.T
