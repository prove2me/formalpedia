-- Prove2me | solution 1 for Gp91.GlobalTheory.CayleyChoice.wt_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:16:05.926417+00:00
-- url     : https://prove2.me/submissions/281e3e1a-0dbc-435c-8849-6117e1d95950

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_9a.hex_7a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CayleyExistsAndAny
import Theorems.hex_15.hex_04.Thm_Gp91_GlobalTheory_CayleyChoice_Kset_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Gp91.GlobalTheory.CayleyChoice
theorem _root_.solution (T : H ≃ₗᵢ[ℂ] H) (h : ∀ g ∈ UJset ε, ∀ v, T (σ' g v) = σ g (T v)) {μ : Fin n → ℝ} {v : H}
    (hv : IsWtOn (Kset ε) σ' μ v) : IsWtOn (Kset ε) σ μ (T v) := by
  intro θ hθ
  rw [← h _ (Kset_sub hθ), hv θ hθ, map_smul]
end Gp91.GlobalTheory.CayleyChoice
