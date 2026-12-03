-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.vb_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:59:36.432286+00:00
-- url     : https://prove2.me/submissions/407a08ad-988d-4a47-bb70-a63be5541138

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_c0.hex_64.Thm_Formalism_L2_Col_int_gap
import Theorems.hex_95.hex_fa.Thm_Formalism_L2_Col_RowPar_bAt_of
import Theorems.hex_c2.hex_e5.Thm_Formalism_L2_Col_RowPar_vb_lo
import Theorems.hex_5c.hex_de.Thm_Formalism_L2_Col_RowPar_vb_hi
import Theorems.hex_de.hex_b1.Thm_Formalism_L2_Col_RowPar_b_step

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
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution {n : ℕ} (h : n + 1 < R.k - 1 + R.m) : (of P).vb (n + 1) + 1 ≤ (of P).vb n := by
  rcases lt_or_ge (n + 1) (R.k - 1) with h1 | h1
  · rw [vb_lo P h1, vb_lo P (by omega : n < R.k - 1)]
    have a1 := P.u_gt_v ⟨n + 1, h1⟩
    have a2 := P.v_gt_u ⟨n, by omega⟩
    exact int_gap (P.v_int _) (P.v_int _) (lt_trans a1 a2)
  · rcases lt_or_ge n (R.k - 1) with h2 | h2
    · have hm : 0 < R.m := by omega
      have hk : 0 < R.k := by omega
      have hn : n + 1 - (R.k - 1) = 0 := by omega
      rw [vb_hi P (n := n + 1) (by omega), vb_lo P h2, hn, bAt_of P hm]
      have a1 := P.u_last_gt hk hm
      have hu : (⟨R.k - 1, by omega⟩ : Fin R.k) = ⟨n + 1, by omega⟩ := Fin.ext (by show R.k - 1 = n + 1; omega)
      rw [hu] at a1
      have a2 := P.v_gt_u ⟨n, h2⟩
      obtain ⟨z, hz⟩ := P.b_int ⟨0, hm⟩
      exact int_gap ⟨-z, by rw [hz]; push_cast; ring⟩ (P.v_int _) (lt_trans a1 a2)
    · have e1 : n + 1 - (R.k - 1) = (n - (R.k - 1)) + 1 := by omega
      rw [vb_hi P (n := n + 1) (by omega), vb_hi P (n := n) (by omega), e1]
      have := b_step P (c := n - (R.k - 1)) (by omega)
      linarith
end Formalism.L2.Col.RowPar
