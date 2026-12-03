-- Prove2me | solution 1 for Formalism.L2.Col.Wts.nuW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:33:46.061959+00:00
-- url     : https://prove2.me/submissions/e8ed8b5d-ec69-40c3-9b6d-625b52d2a5b5

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_11.hex_6f.Thm_Formalism_L2_Col_RowPar_eAt_of
import Theorems.hex_e6.hex_8b.Thm_Formalism_L2_Col_wG_int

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
theorem _root_.solution (u : Word) {j : ℕ} (hj : j < R.m) (τ : X.Tau) (i : Fin (R.N j)) :
    ((W.nuW u (j + 1) τ).w i : ℚ) = (W.lamN u j τ).w i + wG R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) := by
  obtain ⟨e, he⟩ := (W.hc u τ).e_int ⟨j, hj⟩
  obtain ⟨y, hy⟩ := wG_int R e (j + 1)
  have hwe : wG R ((RowPar.of (W.hc u τ)).eAt j) (j + 1) = y := by
    rw [RowPar.eAt_of (W.hc u τ) hj, he, hy]
  show (((W.lamN u j τ).w i + ⌊wG R ((RowPar.of (W.hc u τ)).eAt j) (j + 1)⌋ : ℤ) : ℚ) = _
  rw [hwe, Int.floor_intCast]
  push_cast
  rw [← hwe, RowPar.eAt_of (W.hc u τ) hj]
end Formalism.L2.Col.Wts
