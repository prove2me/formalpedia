-- Prove2me | solution 1 for GlobalTheory.CoverDS.HasTypes.exists_isHW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:06.793995+00:00
-- url     : https://prove2.me/submissions/b995f23d-95f0-4f2f-9cae-ca86f6a34b2d

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.L2.Theta Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoverDS
open GlobalTheory.Published
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.CoverDS
namespace HasTypes
theorem _root_.solution {R : DSRep T} {lam : Ix p q → ℚ} (h : HasTypes R lam) :
    ∃ v, IsHW R.HK.act (blattner lam) v := by
  have : hwSub R.HK.act (blattner lam) ≠ ⊥ := fun h0 => by
    have := h.1
    rw [h0, finrank_bot] at this
    exact zero_ne_one this
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨v, h0, hv⟩
end HasTypes
end GlobalTheory.CoverDS
