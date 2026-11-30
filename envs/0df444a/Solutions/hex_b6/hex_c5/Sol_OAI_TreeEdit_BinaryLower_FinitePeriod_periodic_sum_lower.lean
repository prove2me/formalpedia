-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.FinitePeriod.periodic_sum_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T19:37:27.871752+00:00
-- url     : https://prove2.me/submissions/e18a9449-ebae-4afe-b707-6f5156c68848

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/FinitePeriod.lean:L33-L57
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.FinitePeriod.periodic_sum_lower. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool

-- ---- from OAI.Combinatorics.BinaryEdit.FinitePeriod ----
namespace OAI

/-!
# Short-period detection for the finite-tree obstruction

Complete-period averaging gives the short-period detection estimate in
`prop:finite-lower`.
-/

open scoped BigOperators

namespace TreeEdit.BinaryLower.FinitePeriod

lemma sum_range_period_mul {f : ℕ → ℝ} {q : ℕ}
    (hperiod : Function.Periodic f q) (n : ℕ) :
    ∑ s ∈ Finset.range (n * q), f s =
      (n : ℝ) * ∑ s ∈ Finset.range q, f s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : (∑ s ∈ Finset.range q, f (n * q + s)) =
          ∑ s ∈ Finset.range q, f s := by
        apply Finset.sum_congr rfl
        intro s hs
        simpa [Nat.add_comm] using hperiod.nat_mul n s
      rw [hshift]
      push_cast
      ring

/-- Full periods occupy at least half of any interval of length at least twice
its positive period. No divisibility of `J` by `q` is required. -/
lemma periodic_sum_lower {f : ℕ → ℝ} {q J : ℕ}
    (hq : 0 < q) (hJ : 2 * q ≤ J)
    (hperiod : Function.Periodic f q) (hnonneg : ∀ s, 0 ≤ f s)
    (hcycle : ∑ s ∈ Finset.range q, f s = 2 * (q : ℝ)) :
    (J : ℝ) ≤ ∑ s ∈ Finset.range J, f s := by
  have hqJ : q ≤ J := by omega
  have hdiv : 1 ≤ J / q := Nat.div_pos hqJ hq
  have hfull : q ≤ J / q * q := by
    simpa using Nat.mul_le_mul_right q hdiv
  have hrem : J % q < q := Nat.mod_lt J hq
  have hdecomp := Nat.mod_add_div J q
  rw [Nat.mul_comm q (J / q)] at hdecomp
  have hhalf : J ≤ 2 * (J / q * q) := by omega
  have hsub : J / q * q ≤ J := Nat.div_mul_le_self J q
  calc
    (J : ℝ) ≤ 2 * ((J / q : ℕ) : ℝ) * (q : ℝ) := by
      exact_mod_cast (show J ≤ 2 * (J / q) * q by simpa [Nat.mul_assoc] using hhalf)
    _ = ∑ s ∈ Finset.range (J / q * q), f s := by
      rw [sum_range_period_mul hperiod, hcycle]
      ring
    _ ≤ ∑ s ∈ Finset.range J, f s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
        (fun s _ _ => hnonneg s)

end TreeEdit.BinaryLower.FinitePeriod

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.FinitePeriod
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.FinitePeriod.periodic_sum_lower := @_root_.OAI.TreeEdit.BinaryLower.FinitePeriod.periodic_sum_lower
