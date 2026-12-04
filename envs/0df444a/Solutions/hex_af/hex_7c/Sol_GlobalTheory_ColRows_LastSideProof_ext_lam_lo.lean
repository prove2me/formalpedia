-- Prove2me | solution 1 for GlobalTheory.ColRows.LastSideProof.ext_lam_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:32:09.77666+00:00
-- url     : https://prove2.me/submissions/29e72bd4-6517-4e8d-991b-4af4ca28b63d

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
import Theorems.hex_84.hex_8f.Thm_GlobalTheory_BranchMembers_lamTrue_lo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows GlobalTheory.ColRows.LastSideProof
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (u : Word) (τ : X.Tau)
namespace GlobalTheory.ColRows.LastSideProof
theorem _root_.solution (i : ℕ) (hi : i < R.k) :
    (ext (W.lamTrue u R.m τ) i : ℚ) =
      (W.hc u τ).u ⟨i, hi⟩ - ((R.k : ℚ) - 1) / 2 + (i : ℚ) - (R.m : ℚ) * (((R.t : ℚ) + 1) / 2) := by
  have hiN : i < R.N R.m := by unfold Ranks.N; omega
  rw [ext, dif_pos hiN]
  exact GlobalTheory.BranchMembers.lamTrue_lo W u τ ⟨i, hiN⟩ ⟨i, hi⟩ rfl
end GlobalTheory.ColRows.LastSideProof
