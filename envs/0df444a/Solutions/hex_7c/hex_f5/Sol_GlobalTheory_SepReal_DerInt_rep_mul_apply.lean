-- Prove2me | solution 1 for GlobalTheory.SepReal.DerInt.rep_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:21.174299+00:00
-- url     : https://prove2.me/submissions/10b9cb01-edc0-4a12-98cb-b5bed1e9c653

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.DerInt
namespace GlobalTheory.SepReal.DerInt
theorem _root_.solution {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Mat m → (H →L[ℂ] H)} (hπ : IsURepOn (UJset ε) π) {a b : Mat m} (ha : a ∈ UJset ε) (hb : b ∈ UJset ε) (x : H) :
    π (a * b) x = π a (π b x) := by
  rw [hπ.1.2 a ha b hb]; rfl
end GlobalTheory.SepReal.DerInt
