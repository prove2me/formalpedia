-- Prove2me | solution 1 for GlobalTheory.BranchMembers.sgTrue_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:32:22.383198+00:00
-- url     : https://prove2.me/submissions/ac583c52-4dc8-42d2-a72f-06aad7c5b218

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Theorems.hex_50.hex_1b.Thm_Formalism_L2_Col_RowPar_sgTrue_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
open GlobalTheory GlobalTheory.BranchMembers
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
namespace GlobalTheory.BranchMembers
theorem _root_.solution (hW : W.Ok) (u : Word) (τ : X.Tau) (i : Fin (R.N R.m - 1)) :
    ((W.sgTrue τ).w i : ℚ) =
      (RowPar.of (W.hc u τ)).sgHC i.1 - RowPar.sh R - ((R.k : ℚ) - 2) / 2 - (R.m : ℚ) * (((R.t : ℚ) + 1) / 2) + (i.1 : ℚ) := by
  unfold Wts.sgTrue
  rw [← hW.hc_row u τ, RowPar.sgTrue_eq]
  unfold rhoVec
  have c1 : ((R.N R.m - 1 : ℕ) : ℚ) = (R.k : ℚ) + (R.m : ℚ) * ((R.t : ℚ) + 1) - 1 := by
    rw [Nat.cast_sub (R.N_pos R.m)]
    unfold Ranks.N
    push_cast
    ring
  rw [c1]
  ring
end GlobalTheory.BranchMembers
