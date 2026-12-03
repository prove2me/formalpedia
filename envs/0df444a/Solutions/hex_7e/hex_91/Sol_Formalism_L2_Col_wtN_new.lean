-- Prove2me | solution 1 for Formalism.L2.Col.wtN_new
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:17.846071+00:00
-- url     : https://prove2.me/submissions/ea3ef175-c7d8-4e4f-a32d-a8228b924e6f

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas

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
namespace Formalism.L2.Col
theorem _root_.solution {R : Ranks} (P : HCParam R) {j : ℕ} (hj : j < R.m) {n : ℕ} (h1 : R.N j ≤ n) (h2 : n < R.N (j + 1)) :
    Examples₂.wtN P n = -wG R (P.e ⟨j, hj⟩) (j + 1) := by
  have h1' : R.k + j * (R.t + 1) ≤ n := h1
  have h2' : n < R.k + (j + 1) * (R.t + 1) := h2
  have hb : Examples₂.blkN R n = j :=
    Nat.div_eq_of_lt_le (by omega) (show n - R.k < (j + 1) * (R.t + 1) by omega)
  have hbm : Examples₂.blkN R n < R.m := hb ▸ hj
  unfold Examples₂.wtN
  rw [dif_neg (by omega : ¬ n < R.k), dif_pos hbm]
  have e : (⟨Examples₂.blkN R n, hbm⟩ : Fin R.m) = ⟨j, hj⟩ := Fin.ext hb
  rw [e, hb]
end Formalism.L2.Col
