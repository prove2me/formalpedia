-- Prove2me | solution 1 for GlobalTheory.BranchMembers.lamTrue_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:32:12.876663+00:00
-- url     : https://prove2.me/submissions/6889e45c-1ab2-499b-ab22-652a6e0c9dcb

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Theorems.hex_34.hex_f4.Thm_Formalism_L2_Col_Wts_lamN_eq
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_Col_Wts_lamTrue_eq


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
theorem _root_.solution (u : Word) (τ : X.Tau) (i : Fin (R.N R.m)) (j : Fin R.k) (h : i.1 = j.1) :
    ((W.lamTrue u R.m τ).w i : ℚ) =
      (W.hc u τ).u j - ((R.k : ℚ) - 1) / 2 + (j.1 : ℚ) - (R.m : ℚ) * (((R.t : ℚ) + 1) / 2) := by
  have hi : i.1 < R.k := h ▸ j.2
  have e : (⟨i.1, hi⟩ : Fin R.k) = j := Fin.ext h
  rw [Wts.lamTrue_eq, Wts.lamN_eq W u le_rfl, dif_pos hi, e]
  unfold hcToWeightQ rhoVec
  ring
end GlobalTheory.BranchMembers
