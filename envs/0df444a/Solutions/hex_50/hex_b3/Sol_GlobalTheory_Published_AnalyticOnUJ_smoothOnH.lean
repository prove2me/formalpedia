-- Prove2me | solution 1 for GlobalTheory.Published.AnalyticOnUJ.smoothOnH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:18:45.628058+00:00
-- url     : https://prove2.me/submissions/e319722a-734f-4e95-96ef-ddf5e8f09bd6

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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : AnalyticOnUJ ε f) :
    Formalism.QuantumDeterminants.SmoothOnH (Formalism.REAL.Jm ε) f := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, h0, hF, he⟩ := hf g₀ hg₀
  exact ⟨U, F, hU, h0, hF.contDiffOn_of_completeSpace, he⟩
end AnalyticOnUJ
end GlobalTheory.Published
