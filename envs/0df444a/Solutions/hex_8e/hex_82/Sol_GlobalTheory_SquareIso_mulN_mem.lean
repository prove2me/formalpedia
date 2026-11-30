-- Prove2me | solution 1 for GlobalTheory.SquareIso.mulN_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:03.167098+00:00
-- url     : https://prove2.me/submissions/c30ad17c-8df6-46bf-a8f7-581a348b6355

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
theorem _root_.solution {B : Set E} (n : ℤ) {P : Pt E g} (hP : P ∈ cov B g) : mulN n P ∈ cov B g :=
  ⟨hP.1, trivial⟩
end GlobalTheory.SquareIso
