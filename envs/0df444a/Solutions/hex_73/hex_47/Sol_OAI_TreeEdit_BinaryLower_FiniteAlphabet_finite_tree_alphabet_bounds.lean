-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.FiniteAlphabet.finite_tree_alphabet_bounds
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:20:09.805217+00:00
-- url     : https://prove2.me/submissions/355a6d21-27b8-4c10-8aa8-36d30ace41f8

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
open scoped BigOperators


theorem solution {k : ℕ} (hk : 2 ≤ k)
    (Q : Word (Fin (20 * k)) k → ℕ)
    (hQpos : ∀ a, 0 < Q a) (hQupper : ∀ a, Q a ≤ 2 * k ^ (5 * k)) :
    Finite (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) ∧
    1 ≤ Nat.card (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) ∧
    Nat.card (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) ≤
      (20 * k * k ^ (20 * k)) ^ k := by
  haveI : ∀ a, NeZero (Q a) := fun a => ⟨(hQpos a).ne'⟩
  haveI : Fintype (Word (Fin (20 * k)) k) := (inferInstance : Fintype (List.Vector (Fin (20 * k)) k))
  have hc : Fintype.card (Word (Fin (20 * k)) k) = (20 * k) ^ k := by
    rw [show Fintype.card (Word (Fin (20 * k)) k) = Fintype.card (List.Vector (Fin (20 * k)) k) from
      Fintype.card_congr (Equiv.refl _), card_vector, Fintype.card_fin]
  have hcard : Nat.card (Σ a : Word (Fin (20 * k)) k, ZMod (Q a)) = ∑ a, Q a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [ZMod.card]
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hcard]
    let a0 : Word (Fin (20 * k)) k := ⟨List.replicate k ⟨0, by omega⟩, by simp⟩
    calc 1 ≤ Q a0 := hQpos a0
      _ ≤ ∑ a, Q a := Finset.single_le_sum (fun a _ => Nat.zero_le _) (Finset.mem_univ a0)
  · rw [hcard]
    have h1 : ∑ a, Q a ≤ (20 * k) ^ k * (2 * k ^ (5 * k)) := by
      calc ∑ a, Q a ≤ ∑ _a : Word (Fin (20 * k)) k, 2 * k ^ (5 * k) :=
            Finset.sum_le_sum fun a _ => hQupper a
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, hc, smul_eq_mul]
    have h2 : 2 * k ^ (5 * k) ≤ k ^ (20 * k * k) := by
      calc 2 * k ^ (5 * k) ≤ k * k ^ (5 * k) := Nat.mul_le_mul_right _ hk
        _ = k ^ (5 * k + 1) := by ring
        _ ≤ k ^ (20 * k * k) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    calc ∑ a, Q a ≤ (20 * k) ^ k * (2 * k ^ (5 * k)) := h1
      _ ≤ (20 * k) ^ k * k ^ (20 * k * k) := Nat.mul_le_mul_left _ h2
      _ = (20 * k * k ^ (20 * k)) ^ k := by rw [mul_pow (20 * k), ← pow_mul]

