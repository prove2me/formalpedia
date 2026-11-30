-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_ColimEx___tr_66f03147af24
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:35.164503+00:00
-- url     : https://prove2.me/submissions/0bbdc4e8-02eb-4a35-8275-0ef195f95001

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
import Theorems.hex_24.hex_b6.Thm_GlobalTheory_CompanionTheory_ColimEx_tr_eq_trA
import Theorems.hex_28.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_ColimEx___trA_30833d9f4a73

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))
namespace GlobalTheory.CompanionTheory.ColimEx
theorem _root_.solution (n k : ℕ) (x : G n) : ι f (n + k) (tr f n k x) = ι f n x := by
  rw [tr_eq_trA, ι_trA]
end GlobalTheory.CompanionTheory.ColimEx
