-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.FiniteAlphabet.finite_tree_alphabet_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T20:14:00.174597+00:00
-- url     : https://prove2.me/submissions/7c4f3bda-e314-428e-80a2-67603e27a6e5

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/FiniteAlphabet.lean:L80-L99
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.FiniteAlphabet.finite_tree_alphabet_bounds. The node keeps its source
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
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Theorems.hex_ff.hex_dc.Thm_OAI_TreeEdit_BinaryLower_FiniteAlphabet_tagged_alphabet_card_le

-- ---- from OAI.Combinatorics.BinaryEdit.FiniteAlphabet ----
namespace OAI

namespace TreeEdit.BinaryLower.FiniteAlphabet

open scoped BigOperators

/-- The numerical alphabet budget holds already for every `k≥2`. -/
theorem residue_budget_le_word_length {k : ℕ} (hk : 2 ≤ k) :
    (20 * k) ^ k * (2 * k ^ (5 * k)) ≤ (20 * k * k ^ (20 * k)) ^ k := by
  rw [mul_pow (20 * k) (k ^ (20 * k)) k]
  apply Nat.mul_le_mul_left
  calc
    2 * k ^ (5 * k) ≤ k * k ^ (5 * k) := Nat.mul_le_mul_right _ hk
    _ = k ^ (5 * k + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ (k ^ (20 * k)) ^ k := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      nlinarith

/-- The literal tagged residue alphabet satisfies the cardinal hypotheses of
the fixed-length binary conversion theorem. -/
theorem finite_tree_alphabet_bounds {k : ℕ} (hk : 2 ≤ k)
    (Q : Word (Fin (20 * k)) k → ℕ)
    (hQpos : ∀ a, 0 < Q a) (hQupper : ∀ a, Q a ≤ 2 * k ^ (5 * k)) :
    Finite (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) ∧
    1 ≤ Nat.card (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) ∧
    Nat.card (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) ≤
      (20 * k * k ^ (20 * k)) ^ k := by
  classical
  let : Fintype (Word (Fin (20 * k)) k) :=
    Fintype.ofEquiv (Fin k → Fin (20 * k))
      (Equiv.vectorEquivFin (Fin (20 * k)) k).symm
  let (a : Word (Fin (20 * k)) k) : NeZero (Q a) := ⟨Nat.ne_of_gt (hQpos a)⟩
  let a : Word (Fin (20 * k)) k :=
    ⟨List.replicate k ⟨0, by omega⟩, by simp⟩
  let : Nonempty (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) := ⟨⟨a, 0⟩⟩
  refine ⟨inferInstance, Nat.card_pos, ?_⟩
  exact (tagged_alphabet_card_le Q hQpos hQupper).trans
    (residue_budget_le_word_length hk)

end TreeEdit.BinaryLower.FiniteAlphabet

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.FiniteAlphabet
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.FiniteAlphabet.finite_tree_alphabet_bounds := @_root_.OAI.TreeEdit.BinaryLower.FiniteAlphabet.finite_tree_alphabet_bounds
