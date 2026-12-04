-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.key_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:15:46.094252+00:00
-- url     : https://prove2.me/submissions/b9cfe449-6215-478e-8195-c31f4522c6e3

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem solution {j' : GL (A ⊕ D) k} (hj : j' ∈ parahoric k A D) {E T : GL D k} (hE : E ∈ KO k D)
    (hEj : E.val = j'.val.toBlocks₂₂) (hT : IsIntM (T⁻¹).val) (h12 : IsIntM (j'.val.toBlocks₁₂ * T.val)) :
    (dg A (E * T))⁻¹ * (j' * dg A T) ∈ parahoric k A D := by
  classical
  have hI := Valuation.integer.integers (valuation k)
  have crit : ∀ g : GL (A ⊕ D) k, IsIntM g.val → valuation k g.val.det = 1 →
      (∀ i j, valuation k (g.val (.inr i) (.inl j)) < 1) → g ∈ parahoric k A D := by
    intro g hg hd hl
    let M : Matrix (A ⊕ D) (A ⊕ D) 𝒪[k] := fun i j => ⟨g.val i j, hg i j⟩
    have hM : (algebraMap 𝒪[k] k).mapMatrix M = g.val := by ext i j; rfl
    have hdet : algebraMap 𝒪[k] k M.det = g.val.det := by
      rw [RingHom.map_det, hM]
    have hu : IsUnit M.det := by
      apply hI.isUnit_iff_valuation_eq_one.2
      change valuation k (algebraMap 𝒪[k] k M.det) = 1
      rw [hdet]; exact hd
    refine ⟨Matrix.nonsingInvUnit M hu, ?_, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_comap, GlobalTheory.SmGL.mem_parab]
      intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · (simp [GlobalTheory.SmGL.blk, two] at hij) <;> exact absurd hij (by decide)
      · (simp [GlobalTheory.SmGL.blk, two] at hij) <;> exact absurd hij (by decide)
      · change IsLocalRing.residue 𝒪[k] (M (.inr i) (.inl j)) = 0
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        have := hI.isUnit_iff_valuation_eq_one.1 hu'
        have h2 := hl i j
        change valuation k (g.val (.inr i) (.inl j)) = 1 at this
        rw [this] at h2; exact lt_irrefl _ h2
      · (simp [GlobalTheory.SmGL.blk, two] at hij) <;> exact absurd hij (by decide)
    · ext i j
      change (algebraMap 𝒪[k] k) (M i j) = g.val i j
      rfl
  have intMul : ∀ {m l n : Type} [Fintype l] (P : Matrix m l k) (Q : Matrix l n k),
      IsIntM P → IsIntM Q → IsIntM (P * Q) := by
    intro m l n _ P Q hP hQ i j
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ (fun x _ => Subring.mul_mem _ (hP i x) (hQ x j))
  -- facts about j'
  obtain ⟨J, hJ, hJe⟩ := hj
  have hjint : IsIntM j'.val := by
    intro i j; rw [← hJe]; exact (J.val i j).2
  have hjdet : valuation k j'.val.det = 1 := by
    rw [← hJe]
    change valuation k ((algebraMap 𝒪[k] k).mapMatrix J.val).det = 1
    rw [← RingHom.map_det]
    apply hI.isUnit_iff_valuation_eq_one.1
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det J).isUnit
  have hjl : ∀ i j, valuation k (j'.val (.inr i) (.inl j)) < 1 := by
    intro i j
    have h0 := (GlobalTheory.SmGL.mem_parab.1 (Subgroup.mem_comap.1 hJ)) (.inr i) (.inl j)
      (by simp [GlobalTheory.SmGL.blk, two])
    change IsLocalRing.residue 𝒪[k] (J.val (.inr i) (.inl j)) = 0 at h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h0
    rw [← hJe]
    change valuation k ((J.val (.inr i) (.inl j) : 𝒪[k]) : k) < 1
    exact lt_of_le_of_ne (hI.map_le_one _) (fun h => h0 (hI.isUnit_iff_valuation_eq_one.2 h))
  obtain ⟨E0, hE0⟩ := hE
  have hEinv : IsIntM (E⁻¹).val := by
    intro i j; rw [← hE0, ← map_inv]; exact ((E0⁻¹).val i j).2
  have hEdet : valuation k E.val.det = 1 := by
    rw [← hE0]
    change valuation k ((algebraMap 𝒪[k] k).mapMatrix E0.val).det = 1
    rw [← RingHom.map_det]
    apply hI.isUnit_iff_valuation_eq_one.1
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det E0).isUnit
  -- the matrix
  have hdg : ∀ G : GL D k, (dg A G).val = fromBlocks 1 0 0 G.val := fun G => rfl
  set W : Matrix D D k := ((E * T)⁻¹).val with hW
  have hWint : IsIntM W := by
    rw [hW, _root_.mul_inv_rev, Units.val_mul]; exact intMul _ _ hT hEinv
  have h22 : W * (j'.val.toBlocks₂₂ * T.val) = 1 := by
    rw [← hEj, ← Units.val_mul, hW, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hX : ((dg A (E * T))⁻¹ * (j' * dg A T)).val =
      fromBlocks j'.val.toBlocks₁₁ (j'.val.toBlocks₁₂ * T.val) (W * j'.val.toBlocks₂₁) 1 := by
    rw [Units.val_mul, Units.val_mul, ← map_inv, hdg, hdg]
    conv_lhs => rw [← fromBlocks_toBlocks j'.val]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [h22]
  apply crit
  · rw [hX]
    rintro (i | i) (j | j)
    · simp only [fromBlocks_apply₁₁]; exact hjint (.inl i) (.inl j)
    · simpa using h12 i j
    · simpa using intMul W j'.val.toBlocks₂₁ hWint (fun a b => hjint _ _) i j
    · simp only [fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  · rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv, map_mul]
    have hd : ∀ G : GL D k, Matrix.GeneralLinearGroup.det (dg A G) = Matrix.GeneralLinearGroup.det G := by
      intro G; ext; simp [Matrix.GeneralLinearGroup.val_det_apply, hdg, det_fromBlocks_zero₂₁]
    rw [hd, hd, map_mul]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply,
      map_mul, map_inv₀, hjdet, hEdet]
    have hT0 : valuation k T.val.det ≠ 0 := by
      rw [Valuation.ne_zero_iff, ← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _
    field_simp
    all_goals rw [← Matrix.GeneralLinearGroup.val_det_apply, hd, Matrix.GeneralLinearGroup.val_det_apply]
  · intro i j
    rw [hX]
    simp only [fromBlocks_apply₂₁]
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero (fun l _ => ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((valuation k).mem_integer_iff _).1 (hWint i l))) (hjl l j)
