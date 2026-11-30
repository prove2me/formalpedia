-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.exists_normalized_embedding
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:26:43.291902+00:00
-- url     : https://prove2.me/submissions/1495b9ef-9d61-4fa1-8996-aeb866997008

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower
open scoped ENNReal
variable {X Y : Type*}


theorem solution [Finite X] [Nontrivial X]
    (ρ : X → X → ℝ) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hdiag : ∀ x, ρ x x = 0) (hpos : ∀ x y, x ≠ y → 0 < ρ x y)
    (f : X → RealL1) (hf : Function.Injective f) :
    ∃ g : X → RealL1, Function.Injective g ∧
      ∀ x y, ρ x y ≤ ‖g x - g y‖ ∧ ‖g x - g y‖ ≤ distortion ρ f * ρ x y := by
  set S1 := sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ‖f x - f y‖ / ρ x y} with hS1
  set S2 := sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ρ x y / ‖f x - f y‖} with hS2
  have hb1 : BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ‖f x - f y‖ / ρ x y} := by
    refine ((Set.finite_range (fun p : X × X => ‖f p.1 - f p.2‖ / ρ p.1 p.2)).subset ?_).bddAbove
    rintro r ⟨x, y, -, rfl⟩; exact ⟨(x, y), rfl⟩
  have hb2 : BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ρ x y / ‖f x - f y‖} := by
    refine ((Set.finite_range (fun p : X × X => ρ p.1 p.2 / ‖f p.1 - f p.2‖)).subset ?_).bddAbove
    rintro r ⟨x, y, -, rfl⟩; exact ⟨(x, y), rfl⟩
  have hnorm : ∀ x y, x ≠ y → 0 < ‖f x - f y‖ := fun x y h =>
    norm_pos_iff.2 (sub_ne_zero.2 (hf.ne h))
  have h1 : ∀ x y, x ≠ y → ‖f x - f y‖ / ρ x y ≤ S1 := fun x y h => le_csSup hb1 ⟨x, y, h, rfl⟩
  have h2 : ∀ x y, x ≠ y → ρ x y / ‖f x - f y‖ ≤ S2 := fun x y h => le_csSup hb2 ⟨x, y, h, rfl⟩
  obtain ⟨x0, y0, hxy0⟩ := exists_pair_ne X
  have hS2pos : 0 < S2 := lt_of_lt_of_le (div_pos (hpos x0 y0 hxy0) (hnorm x0 y0 hxy0)) (h2 x0 y0 hxy0)
  refine ⟨fun x => S2 • f x, ?_, ?_⟩
  · intro x y hxy
    exact hf (smul_right_injective _ hS2pos.ne' hxy)
  · intro x y
    have hd : ‖S2 • f x - S2 • f y‖ = S2 * ‖f x - f y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hS2pos.le]
    rw [hd]
    by_cases hxy : x = y
    · subst hxy; simp [hdiag]
    have hn := hnorm x y hxy
    have hp := hpos x y hxy
    have a1 := h1 x y hxy
    have a2 := h2 x y hxy
    rw [div_le_iff₀ hp] at a1
    rw [div_le_iff₀ hn] at a2
    have : distortion ρ f = S1 * S2 := rfl
    rw [this]
    constructor
    · linarith
    · nlinarith

