-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wb_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:54:29.130723+00:00
-- url     : https://prove2.me/submissions/fc058829-0f6b-403f-a49f-3fdd1240f440

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Theorems.hex_7a.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_vstep
import Theorems.hex_80.hex_52.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_cstep
import Theorems.hex_e5.hex_54.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_one
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1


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
theorem _root_.solution (hP : IsPair A Ai Ci mu lam) (hr : 2 * s + 1 ≤ r) (i : ℕ) (hi : i ≤ s) :
    (∀ t, t < i → 0 ≤ wbK mu (2 * i + 1) t) ∧ (∀ t, i ≤ t → t + i < r → wbK mu (2 * i + 1) t = 0) ∧
      (∀ t, r ≤ t + i → wbK mu (2 * i + 1) t ≤ 0) := by
  induction i with
  | zero =>
    refine ⟨fun t ht => absurd ht (by omega), fun t _ _ => wb_one hP t, fun t _ => ?_⟩
    rw [wb_one hP t]
  | succ i ih =>
    obtain ⟨p1, p2, p3⟩ := ih (by omega)
    have hv := wb_vstep hP (2 * i + 1) (by omega) (Or.inr (by omega))
    have hc := wb_cstep hP (2 * i + 2) (by omega) (by omega)
    have e1 : 2 * i + 1 + 1 = 2 * i + 2 := rfl
    have e2 : 2 * (i + 1) + 1 = 2 * i + 2 + 1 := by ring
    rw [e1] at hv
    rw [e2]

    have v1 : ∀ t, t ≤ i → 0 ≤ wbK mu (2 * i + 2) t := fun t ht => by
      rcases Nat.lt_or_ge t i with h | h
      · exact le_trans (p1 t h) (hv.1 t (by omega))
      · have : t = i := by omega
        subst this; exact le_trans (le_of_eq (p2 t le_rfl (by omega)).symm) (hv.1 t (by omega))
    have v2 : ∀ t, i + 1 ≤ t → t + i < r → wbK mu (2 * i + 2) t = 0 := fun t h1 h2 => by
      apply le_antisymm
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        exact le_trans (hv.2 t' (by omega)) (le_of_eq (p2 t' (by omega) (by omega)))
      · exact le_trans (le_of_eq (p2 t (by omega) h2).symm) (hv.1 t (by omega))
    have v3 : ∀ t, r ≤ t + i → wbK mu (2 * i + 2) t ≤ 0 := fun t h1 => by
      by_cases ht : t < r
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        refine le_trans (hv.2 t' (by omega)) ?_
        by_cases h3 : r ≤ t' + i
        · exact p3 t' h3
        · exact le_of_eq (p2 t' (by omega) (by omega))
      · unfold wbK; rw [dif_neg (by omega)]
    refine ⟨fun t ht => ?_, fun t h1 h2 => ?_, fun t h1 => ?_⟩
    · rcases Nat.lt_or_ge (t + 1) (i + 1) with h | h
      · exact le_trans (v1 (t + 1) (by omega)) (hc.2 t (by omega))
      · have : t = i := by omega
        subst this
        exact le_trans (le_of_eq (v2 (t + 1) (by omega) (by omega)).symm) (hc.2 t (by omega))
    · apply le_antisymm
      · exact le_trans (hc.1 t (by omega)) (le_of_eq (v2 t h1 (by omega)))
      · exact le_trans (le_of_eq (v2 (t + 1) (by omega) (by omega)).symm) (hc.2 t (by omega))
    · by_cases ht : t < r
      · refine le_trans (hc.1 t ht) ?_
        by_cases h3 : r ≤ t + i
        · exact v3 t h3
        · exact le_of_eq (v2 t (by omega) (by omega))
      · unfold wbK; rw [dif_neg (by omega)]
end Formalism.MainNotions.ColumnSystems.Pf
