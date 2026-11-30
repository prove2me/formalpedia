-- Prove2me | solution 1 for GlobalTheory.ArchBound.entries_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T00:49:32.464907+00:00
-- url     : https://prove2.me/submissions/f4c1e818-bf92-4367-84c0-d6b71bb5d1ac

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZero
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SylvesterInertiaInvariance
import Definitions.hex_2a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSimilitudeEntrySqBoundStatement
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefMajorantOfPositiveIndexOneStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResolutionFubiniStudyPositive
import Theorems.hex_93.hex_dc.Thm_GlobalTheory_T_hermitian_similitude_entry_sq_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchBound
namespace GlobalTheory.ArchBound
theorem _root_.solution : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ), P.IsHermitian →
    (∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ P *ᵥ x).re) →
    ∃ K : ℝ, ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), 0 < s → Yᴴ * P * Y = (s : ℂ) • P →
      ∀ i j, ‖Y i j‖ ^ 2 ≤ K * s :=
  GlobalTheory.T.hermitian_similitude_entry_sq_bound
end GlobalTheory.ArchBound
