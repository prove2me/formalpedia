-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.IwFact.UpI.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:50.056144+00:00
-- url     : https://prove2.me/submissions/c467b5c2-6480-4716-89e9-d2e67ae0eee7

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Theorems.hex_35.hex_52.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_upper_mul_diag
import Theorems.hex_a8.hex_96.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_upper_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.IwFact
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatPow.IwFact
namespace UpI
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) L} (hA : UpI A) (hB : UpI B) : UpI (A * B) := by
  refine ⟨upper_mul hA.1 hB.1, fun a => ?_, fun a b => ?_⟩
  · rw [upper_mul_diag hA.1 hB.1, hA.2.1, hB.2.1, one_mul]
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' (hB.2.2 k b)).trans (hA.2.2 a k)
end UpI
end GlobalTheory.CompanionTheory.SatPow.IwFact
