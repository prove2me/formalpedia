-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.ParameterImage.image_lower_of_nonexpanding_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:27:36.968358+00:00
-- url     : https://prove2.me/submissions/51203c27-98ad-4c65-80e4-6131b3e8df8f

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

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.ParameterImage
variable {A X : Type*} [Fintype A]


theorem solution
    (G : A → X) (hG : ∃ a b, G a ≠ G b)
    (ρ : X → X → ℝ) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hdiag : ∀ x, ρ x x = 0) (hpos : ∀ x y, x ≠ y → 0 < ρ x y)
    (D : ℝ)
    (hobstruction : ∀ (F : A → RealL1) (C : ℝ), 0 < C →
      (∀ a b, ρ (G a) (G b) / C ≤ ‖F a - F b‖ ∧
        ‖F a - F b‖ ≤ ρ (G a) (G b)) → D ≤ C) :
    2 ≤ (image G).card ∧
      D ≤ c1 {x : X // x ∈ image G} (fun x y => ρ x.val y.val) := by
  classical
  have hcard : 2 ≤ (image G).card := by
    obtain ⟨a, b, hab⟩ := hG
    have ha : G a ∈ image G := (mem_image G _).2 ⟨a, rfl⟩
    have hb : G b ∈ image G := (mem_image G _).2 ⟨b, rfl⟩
    exact Finset.one_lt_card.2 ⟨_, ha, _, hb, hab⟩
  refine ⟨hcard, ?_⟩
  set Y := {x : X // x ∈ image G}
  set ρY : Y → Y → ℝ := fun x y => ρ x.val y.val
  -- nonempty: an injective map into ℓ¹
  have hne : {D' : ℝ | ∃ f : Y → RealL1, Function.Injective f ∧ D' = distortion ρY f}.Nonempty := by
    let e := Fintype.equivFin Y
    let f : Y → RealL1 := fun y => lp.single (E := fun _ : ℕ => ℝ) 1 ((e y : ℕ)) (1:ℝ)
    refine ⟨_, f, ?_, rfl⟩
    intro y z hyz
    by_contra hne'
    have hi : ((e y : ℕ)) ≠ ((e z : ℕ)) := by
      intro h; exact hne' (e.injective (Fin.ext h))
    have := congrArg (fun g : RealL1 => g ((e y : ℕ))) hyz
    simp only [f, lp.single_apply_self, lp.single_apply_ne _ _ _ hi] at this
    norm_num at this
  apply le_csInf hne
  rintro _ ⟨f, hf, rfl⟩
  set S1 := sSup {r : ℝ | ∃ x y : Y, x ≠ y ∧ r = ‖f x - f y‖ / ρY x y} with hS1
  set S2 := sSup {r : ℝ | ∃ x y : Y, x ≠ y ∧ r = ρY x y / ‖f x - f y‖} with hS2
  have hb1 : BddAbove {r : ℝ | ∃ x y : Y, x ≠ y ∧ r = ‖f x - f y‖ / ρY x y} := by
    refine ((Set.finite_range (fun p : Y × Y => ‖f p.1 - f p.2‖ / ρY p.1 p.2)).subset ?_).bddAbove
    rintro r ⟨x, y, -, rfl⟩; exact ⟨(x, y), rfl⟩
  have hb2 : BddAbove {r : ℝ | ∃ x y : Y, x ≠ y ∧ r = ρY x y / ‖f x - f y‖} := by
    refine ((Set.finite_range (fun p : Y × Y => ρY p.1 p.2 / ‖f p.1 - f p.2‖)).subset ?_).bddAbove
    rintro r ⟨x, y, -, rfl⟩; exact ⟨(x, y), rfl⟩
  have hnorm : ∀ x y : Y, x ≠ y → 0 < ‖f x - f y‖ := fun x y h =>
    norm_pos_iff.2 (sub_ne_zero.2 (hf.ne h))
  have hposY : ∀ x y : Y, x ≠ y → 0 < ρY x y := fun x y h =>
    hpos _ _ (fun h' => h (Subtype.ext h'))
  have h1 : ∀ x y : Y, x ≠ y → ‖f x - f y‖ / ρY x y ≤ S1 := fun x y h => le_csSup hb1 ⟨x, y, h, rfl⟩
  have h2 : ∀ x y : Y, x ≠ y → ρY x y / ‖f x - f y‖ ≤ S2 := fun x y h => le_csSup hb2 ⟨x, y, h, rfl⟩
  obtain ⟨a0, b0, hab0⟩ := hG
  let y0 : Y := toImage G a0
  let z0 : Y := toImage G b0
  have hyz0 : y0 ≠ z0 := fun h => hab0 (congrArg Subtype.val h)
  have hS1pos : 0 < S1 := lt_of_lt_of_le (div_pos (hnorm _ _ hyz0) (hposY _ _ hyz0)) (h1 _ _ hyz0)
  have hS2pos : 0 < S2 := lt_of_lt_of_le (div_pos (hposY _ _ hyz0) (hnorm _ _ hyz0)) (h2 _ _ hyz0)
  have hdist : distortion ρY f = S1 * S2 := rfl
  rw [hdist]
  apply hobstruction (fun a => S1⁻¹ • f (toImage G a)) (S1 * S2) (mul_pos hS1pos hS2pos)
  intro a b
  have hd : ‖S1⁻¹ • f (toImage G a) - S1⁻¹ • f (toImage G b)‖ = S1⁻¹ * ‖f (toImage G a) - f (toImage G b)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS1pos.le)]
  rw [hd]
  by_cases hab : toImage G a = toImage G b
  · have hGab : G a = G b := congrArg Subtype.val hab
    rw [hab, hGab, hdiag]; simp
  · have hn := hnorm _ _ hab
    have hp := hposY _ _ hab
    have a1 := h1 _ _ hab
    have a2 := h2 _ _ hab
    rw [div_le_iff₀ hp] at a1
    rw [div_le_iff₀ hn] at a2
    change ρ (G a) (G b) / (S1 * S2) ≤ S1⁻¹ * ‖f (toImage G a) - f (toImage G b)‖ ∧
      S1⁻¹ * ‖f (toImage G a) - f (toImage G b)‖ ≤ ρY (toImage G a) (toImage G b)
    constructor
    · rw [div_le_iff₀ (mul_pos hS1pos hS2pos)]
      have : S1⁻¹ * ‖f (toImage G a) - f (toImage G b)‖ * (S1 * S2) = S2 * ‖f (toImage G a) - f (toImage G b)‖ := by
        field_simp
      rw [this]; exact a2
    · rw [inv_mul_le_iff₀ hS1pos]; linarith

