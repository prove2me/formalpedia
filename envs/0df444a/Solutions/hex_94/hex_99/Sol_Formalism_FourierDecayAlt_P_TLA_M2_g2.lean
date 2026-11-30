-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.g2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:38:38.144958+00:00
-- url     : https://prove2.me/submissions/e67bfcf3-bf59-4bb7-a397-73e84a272c39

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {st : Start A} {X φ τ γ : SlopeTestRemainingChoices S A} (hγ : kMat st γ) : φ * γ ∈ dSpan st X φ τ := by
  unfold dSpan
  exact Submodule.subset_span (Or.inr ⟨γ, hγ, Or.inl rfl⟩)
end Formalism.FourierDecayAlt.P.TLA.M2
