-- Prove2me | solution 1 for Formalism.L2.Col.Wts.nuW_eq_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:50:26.856587+00:00
-- url     : https://prove2.me/submissions/e35617ad-cdd1-4912-9df2-ead305943b41

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_Col_Wts_lamTrue_eq
import Theorems.hex_b1.hex_b8.Thm_Formalism_L2_Col_Wts_nuW_eq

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
    ((W.nuW u (j + 1) τ).w i : ℚ) = (W.lamTrue u j τ).w i + sExp' R ((W.hc u τ).e ⟨j, hj⟩) (j + 1) := by
  rw [nuW_eq W u hj τ i, lamTrue_eq W u j τ i]
  have hN1 : ((R.N (j + 1) : ℕ) : ℚ) = R.k + (j + 1) * (R.t + 1) := by
    unfold Ranks.N; push_cast; ring
  unfold wG sExp'
  rw [hN1]
  push_cast
  ring
end Formalism.L2.Col.Wts
