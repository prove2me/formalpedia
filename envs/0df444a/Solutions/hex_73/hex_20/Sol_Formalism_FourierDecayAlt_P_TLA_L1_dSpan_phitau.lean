-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.dSpan_phitau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:40:20.847677+00:00
-- url     : https://prove2.me/submissions/11eb690f-8672-46a6-894a-e313890dc19f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution {st : Start A} {X φ τ γ : SlopeTestRemainingChoices S A} (h : kMat st γ) : φ * τ * γ ∈ dSpan st X φ τ :=
  Submodule.subset_span (Or.inr ⟨γ, h, Or.inr rfl⟩)
end Formalism.FourierDecayAlt.P.TLA.L1
