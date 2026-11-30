-- Prove2me | solution 1 for GlobalTheory.UnitDet.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:29.494136+00:00
-- url     : https://prove2.me/submissions/4382c67d-67a2-4dc0-8458-fa6ce6e8afcd

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryWithDeterminant
import Theorems.hex_ba.hex_4c.Thm_GlobalTheory_UnitDet_exists_aniso
import Theorems.hex_ad.hex_e9.Thm_GlobalTheory_FlagData_cc_herm
import Theorems.hex_47.hex_07.Thm_GlobalTheory_FlagData_herm_add_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitDet
namespace GlobalTheory.UnitDet
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (u : E), 0 < r → (∀ a b, IsCMField.complexConj E (G a b) = G b a) → G.det ≠ 0 → u * IsCMField.complexConj E u = 1 → ∃ γ : GL (Fin r) E, (∀ x y, herm G ((γ : Matrix (Fin r) (Fin r) E) *ᵥ x) ((γ : Matrix (Fin r) (Fin r) E) *ᵥ y) = herm G x y) ∧ (γ : Matrix (Fin r) (Fin r) E).det = u := by
  intro E _ _ _ r G u hr hG hdet hu
  obtain ⟨e, he⟩ := exists_aniso hdet hr
  have hG' : ∀ a b, ReciprocityTheory.ChartRestriction.G.FD.cc (G a b) = G b a := hG
  have hch : IsCMField.complexConj E (ReciprocityTheory.ChartRestriction.G.FD.herm G e e) = ReciprocityTheory.ChartRestriction.G.FD.herm G e e :=
    GlobalTheory.FlagData.cc_herm hG' e e
  set h := ReciprocityTheory.ChartRestriction.G.FD.herm G e e with hh
  set α : E := (u - 1) / h with hα
  have hdetT : (ReciprocityTheory.ChartRestriction.G.FD.transvMat G e α).det = u := by
    set v : Fin r → E := fun b => α * ∑ k, G b k * ReciprocityTheory.ChartRestriction.G.FD.cc (e k) with hv
    have hT : ReciprocityTheory.ChartRestriction.G.FD.transvMat G e α = 1 + replicateCol (Fin 1) e *
        replicateRow (Fin 1) v := by
      ext a b
      simp [ReciprocityTheory.ChartRestriction.G.FD.transvMat, replicateCol, replicateRow, Matrix.mul_apply, Matrix.one_apply]
      ring
    have hd := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) e v
    rw [hT]
    refine hd.trans ?_
    have : v ⬝ᵥ e = α * h := by
      rw [hh, hv]
      simp only [dotProduct, ReciprocityTheory.ChartRestriction.G.FD.herm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [this, hα]
    field_simp
    ring
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have key : IsCMField.complexConj E α + α + α * IsCMField.complexConj E α * h = 0 := by
    have hca : IsCMField.complexConj E α = (IsCMField.complexConj E u - 1) / h := by
      rw [hα, map_div₀, map_sub, map_one, hch]
    rw [hca, hα]
    field_simp
    linear_combination hu
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdetT ▸ hu0), ?_, ?_⟩
  · intro x y
    show ReciprocityTheory.ChartRestriction.G.FD.herm G (ReciprocityTheory.ChartRestriction.G.FD.transvMat G e α *ᵥ x)
      (ReciprocityTheory.ChartRestriction.G.FD.transvMat G e α *ᵥ y) = ReciprocityTheory.ChartRestriction.G.FD.herm G x y
    rw [GlobalTheory.FlagData.transvMat_mulVec, GlobalTheory.FlagData.transvMat_mulVec, GlobalTheory.FlagData.herm_add_smul_left,
      GlobalTheory.FlagData.herm_add_smul_right, GlobalTheory.FlagData.herm_add_smul_right]
    have e1 : ReciprocityTheory.ChartRestriction.G.FD.cc (α * ReciprocityTheory.ChartRestriction.G.FD.herm G y e) =
        IsCMField.complexConj E α * ReciprocityTheory.ChartRestriction.G.FD.herm G e y := by
      rw [← GlobalTheory.FlagData.cc_herm hG' y e]
      exact map_mul (IsCMField.complexConj E) _ _
    rw [e1, ← hh]
    linear_combination (ReciprocityTheory.ChartRestriction.G.FD.herm G x e * ReciprocityTheory.ChartRestriction.G.FD.herm G e y) * key
  · exact hdetT
end GlobalTheory.UnitDet
