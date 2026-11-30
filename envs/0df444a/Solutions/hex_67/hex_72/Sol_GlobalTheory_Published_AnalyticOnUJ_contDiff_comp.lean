-- Prove2me | solution 1 for GlobalTheory.Published.AnalyticOnUJ.contDiff_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:43.740716+00:00
-- url     : https://prove2.me/submissions/186b9794-9b5f-430d-8573-3466b7df056a

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions.TH (GrpData URep GKMod KFin Smooth ProvA)
open Formalism.MainNotions.SchurIrreducible (IrrU IsHCMod AdmGK IrrGK admQ5)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin UJset)
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published
namespace AnalyticOnUJ
theorem _root_.solution {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : AnalyticOnUJ ε f)
    {x : P → Matrix (Fin n) (Fin n) ℂ} (hx : ∀ a b, ContDiff ℝ ∞ fun t => x t a b)
    (hm : ∀ t, x t ∈ UJset ε) : ContDiff ℝ ∞ fun t => f (x t) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  obtain ⟨U, F, hU, h0, hF, he⟩ := hf _ (hm t₀)
  have hx' : ContDiff ℝ ∞ (fun t => (Matrix.of.symm (x t) : Fin n → Fin n → ℂ)) :=
    contDiff_pi.2 fun a => contDiff_pi.2 fun b => hx a b
  have hc : ContDiffAt ℝ ∞ (fun t => F (Matrix.of.symm (x t))) t₀ :=
    ContDiffAt.comp t₀ (hF _ h0).contDiffAt hx'.contDiffAt
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hx'.continuous.continuousAt.eventually (hU.mem_nhds h0)] with t h2
  exact he _ h2 (hm t)
end AnalyticOnUJ
end GlobalTheory.Published
