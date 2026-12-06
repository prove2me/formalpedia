-- Prove2me | solution 2 for GlobalTheory.T.card_lattice_quot_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:31.408165+00:00
-- url     : https://prove2.me/submissions/4af4ef01-250a-404b-a5fa-1e2118482c8d

import Mathlib
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_22.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
import Theorems.hex_60.hex_20.Thm_GlobalTheory_AdelicLattice_card_quot_extId


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (p : ℕ) (w : HeightOneSpectrum (𝓞 I.E)), p.Prime → Ideal.absNorm w.asIdeal = p → Nat.card (I.Lf ⧸ (extId I w.asIdeal • (⊤ : Submodule (IntAf I.F I.E) I.Lf))) = p ^ I.n := by
  first | exact @GlobalTheory.AdelicLattice.card_quot_extId | exact GlobalTheory.AdelicLattice.card_quot_extId | (intros; apply GlobalTheory.AdelicLattice.card_quot_extId <;> assumption)
end _root_.GlobalTheory.T
