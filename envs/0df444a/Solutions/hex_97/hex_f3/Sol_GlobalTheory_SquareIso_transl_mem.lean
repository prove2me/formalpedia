-- Prove2me | solution 1 for GlobalTheory.SquareIso.transl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:56.722868+00:00
-- url     : https://prove2.me/submissions/fc868ebd-ae50-4da9-9e74-ac429f2ac5a9

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SquareIso
theorem _root_.solution {B : Set E} (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) {P : Pt E g}
    (hP : P ∈ cov B g) : transl τ x P ∈ cov B g :=
  ⟨hP.1, trivial⟩
end GlobalTheory.SquareIso
