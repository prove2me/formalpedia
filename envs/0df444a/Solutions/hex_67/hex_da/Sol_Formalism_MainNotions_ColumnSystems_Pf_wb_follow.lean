-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wb_follow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:52:56.041939+00:00
-- url     : https://prove2.me/submissions/e2c71cea-7698-49c4-abb9-77d3fcfc4249

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Theorems.hex_7a.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_vstep
import Theorems.hex_80.hex_52.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_cstep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hP : IsPair A Ai Ci mu lam) (i0 : ℕ) (i : ℕ) (h0 : i0 ≤ i) (hi : i < s) (hr : s ≤ r) :
    wbK mu (2 * i + 3) (i - i0) ≤ wbK mu (2 * i0 + 2) 0 := by
  induction i with
  | zero =>
    have : i0 = 0 := by omega
    subst this
    exact (wb_cstep hP 2 (by omega) (by omega)).1 0 (by omega)
  | succ i ih =>
    rcases Nat.lt_or_ge i0 (i + 1) with h | h
    · have ih' := ih (by omega) (by omega)
      have hv := (wb_vstep hP (2 * i + 3) (by omega) (Or.inr (by omega))).2 (i - i0) (by omega)
      have hc := (wb_cstep hP (2 * i + 4) (by omega) (by omega)).1 (i + 1 - i0) (by omega)
      have e : i + 1 - i0 = (i - i0) + 1 := by omega
      have e2 : 2 * (i + 1) + 3 = 2 * i + 4 + 1 := by ring
      rw [e2]
      rw [e] at hc ⊢
      exact le_trans hc (le_trans hv ih')
    · have : i0 = i + 1 := by omega
      subst this
      have e2 : 2 * (i + 1) + 3 = 2 * (i + 1) + 2 + 1 := by ring
      rw [e2, Nat.sub_self]
      exact (wb_cstep hP (2 * (i + 1) + 2) (by omega) (by omega)).1 0 (by omega)
end Formalism.MainNotions.ColumnSystems.Pf
