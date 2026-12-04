-- Prove2me | solution 1 for GlobalTheory.Twist.exists_transposeGram_coordinate_homeomorph_symplectic.coordsLin_rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:54:18.249671+00:00
-- url     : https://prove2.me/submissions/d438d9f6-29f2-4c81-810c-b969ee120582

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAddEquivSymplecticCoordsOrientedModel
import Definitions.hex_88.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTransposeGramCoordinateHomeomorphSymplecti
import Theorems.hex_8f.hex_9f.Thm_GlobalTheory_Twist_exists_transposeGram_coordinate_homeomorph_symplectic_map_transpose_submatrix
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Twist GlobalTheory.Twist.exists_transposeGram_coordinate_homeomorph_symplectic
variable {D : D7}
namespace GlobalTheory.Twist.exists_transposeGram_coordinate_homeomorph_symplectic
theorem _root_.solution (S T S' T' : HSp D) (e₁ : Fin T'.rank ≃ Fin S.rank)
    (e₂ : Fin S'.rank ≃ Fin T.rank) (x : WO S' T') : coordsLin S T S' T' e₁ e₂ x ∈ ratL T S ↔ x ∈ ratL T' S' := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨((γ * S.gram⁻¹)ᵀ).submatrix e₁ e₂, ?_⟩
    rw [← (coordsLin S T S' T' e₁ e₂).symm_apply_apply x, ← hγ]
    change (((γ * S.gram⁻¹)ᵀ).submatrix e₁ e₂).map (incA D) =
      ((HMul.hMul (γ.map (incA D)) ((S.gram⁻¹).map (incA D)) : Matrix (Fin T.rank) (Fin S.rank) (AE D))ᵀ).submatrix e₁ e₂
    rw [map_transpose_submatrix, Matrix.map_mul]
  · rintro ⟨γ, rfl⟩
    refine ⟨γᵀ.submatrix e₂.symm e₁.symm * S.gram, ?_⟩
    change (γᵀ.submatrix e₂.symm e₁.symm * S.gram).map (incA D) =
      (HMul.hMul ((γ.map (incA D))ᵀ.submatrix e₂.symm e₁.symm) (S.gram.map (incA D)) : Matrix (Fin T.rank) (Fin S.rank) (AE D))
    rw [Matrix.map_mul, map_transpose_submatrix]
end GlobalTheory.Twist.exists_transposeGram_coordinate_homeomorph_symplectic
