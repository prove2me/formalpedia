-- Prove2me | solution 1 for GlobalTheory.SepReal.embH_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:26.262736+00:00
-- url     : https://prove2.me/submissions/910dfdc3-ee97-48e0-b196-855930f743f3

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws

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
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
variable (e : Option (Fin n) ≃ Fin (n + 1))
namespace GlobalTheory.SepReal
theorem _root_.solution : Function.Injective (embH e) := by
  intro a b h
  ext i j
  rw [← embH_ss e a, h, embH_ss]
end GlobalTheory.SepReal
