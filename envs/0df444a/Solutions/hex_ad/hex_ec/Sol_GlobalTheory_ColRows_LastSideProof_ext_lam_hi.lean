-- Prove2me | solution 1 for GlobalTheory.ColRows.LastSideProof.ext_lam_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:21.710486+00:00
-- url     : https://prove2.me/submissions/3471a48c-28e3-4a03-8720-2c329ba8ef42

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
import Theorems.hex_ea.hex_33.Thm_GlobalTheory_BranchMembers_lamTrue_hi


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
theorem _root_.solution (B ρ : ℕ) (hB : B < R.m) (hρ : ρ < R.t + 1) :
    (ext (W.lamTrue u R.m τ) (R.k + B * (R.t + 1) + ρ) : ℚ) =
      -(RowPar.of (W.hc u τ)).eAt B + (R.k : ℚ) / 2 + (2 * (B : ℚ) + 1) * (((R.t : ℚ) + 1) / 2) -
        (R.m : ℚ) * (((R.t : ℚ) + 1) / 2) := by
  have h1 : (B + 1) * (R.t + 1) ≤ R.m * (R.t + 1) := Nat.mul_le_mul_right _ hB
  have hiN : R.k + B * (R.t + 1) + ρ < R.N R.m := by
    unfold Ranks.N; rw [Nat.succ_mul] at h1; omega
  rw [ext, dif_pos hiN]
  exact GlobalTheory.BranchMembers.lamTrue_hi W u τ ⟨_, hiN⟩ B ρ hρ rfl
end GlobalTheory.ColRows.LastSideProof
