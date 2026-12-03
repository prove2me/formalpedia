-- Prove2me | solution 1 for Formalism.L2.Col.Wts.lamTrue_old
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:36.289039+00:00
-- url     : https://prove2.me/submissions/2d3c51ae-62f2-458e-bfa8-a1b9e5ed4748

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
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
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
namespace Formalism.L2.Col.Wts
theorem _root_.solution (u : Word) {j : ℕ} (hj : j < R.m) (τ : X.Tau) (i : Fin (R.N (j + 1))) (h : i.1 < R.N j) :
    ((W.lamTrue u (j + 1) τ).w i : ℚ) =
      (W.lamTrue u j τ).w ⟨i.1, h⟩ + sExp' R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) - sExp R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) := by
  have e1 := lamN_eq W u (by omega : j + 1 ≤ R.m) τ i
  have e2 := lamN_eq W u hj.le τ ⟨i.1, h⟩
  have hl : ((W.lamN u (j + 1) τ).w i : ℚ) = (W.lamN u j τ).w ⟨i.1, h⟩ := e1.trans e2.symm
  rw [lamTrue_eq W u (j + 1) τ i, lamTrue_eq W u j τ ⟨i.1, h⟩, hl]
  have hN1 : ((R.N (j + 1) : ℕ) : ℚ) = R.k + (j + 1) * (R.t + 1) := by
    unfold Ranks.N; push_cast; ring
  have hN0 : ((R.N (j + 1 - 1) : ℕ) : ℚ) = R.k + j * (R.t + 1) := by
    rw [Nat.add_sub_cancel]; unfold Ranks.N; push_cast; ring
  unfold sExp sExp'
  rw [hN1, hN0]
  push_cast
  ring
end Formalism.L2.Col.Wts
