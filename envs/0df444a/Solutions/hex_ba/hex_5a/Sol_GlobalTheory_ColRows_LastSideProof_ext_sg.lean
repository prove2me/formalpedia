-- Prove2me | solution 1 for GlobalTheory.ColRows.LastSideProof.ext_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:27:20.923532+00:00
-- url     : https://prove2.me/submissions/feafbafd-c63d-4ea3-83fa-4a9f4b05354e

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
import Theorems.hex_70.hex_89.Thm_GlobalTheory_BranchMembers_sgTrue_entry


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
theorem _root_.solution (hW : W.Ok) (i : ℕ) (hi : i < R.N R.m - 1) :
    (ext (W.sgTrue τ) i : ℚ) =
      (RowPar.of (W.hc u τ)).sgHC i - RowPar.sh R - ((R.k : ℚ) - 2) / 2 - (R.m : ℚ) * (((R.t : ℚ) + 1) / 2) + (i : ℚ) := by
  rw [ext, dif_pos hi]
  exact GlobalTheory.BranchMembers.sgTrue_entry W hW u τ ⟨i, hi⟩
end GlobalTheory.ColRows.LastSideProof
