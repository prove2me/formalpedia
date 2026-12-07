-- Prove2me | solution 2 for GlobalTheory.ThK.UnipMat.gramM_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:55.098669+00:00
-- url     : https://prove2.me/submissions/8bfd0226-1f04-451a-a100-08ca63549d53

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_2c.hex_4e.Thm_GlobalTheory_ThK_UnipMat_det_J_ne
import Theorems.hex_dd.hex_85.Thm_GlobalTheory_ThK_UnipMat_basM_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
namespace GlobalTheory.ThK.UnipMat
theorem _root_.solution {B : Base F E} {d₁ r s i₀ i₁ : ℕ} {W : Spc F E (d₁ + 2)} {W₁ : Spc F E d₁} {H' : Plane E (d₁ + 2) d₁}
    (hW : W.IsSkew σ B r s) (hA : H'.IsAdapted σ B W W₁ i₀ i₁) : IsUnit (gramM σ W.J H') := by
  rw [Matrix.isUnit_iff_isUnit_det, gramM, Matrix.det_mul, isUnit_iff_ne_zero]
  refine mul_ne_zero (det_J_ne σ hW) ?_
  have hP : (basM H').det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (basM_isUnit σ hW hA))
  have := AlgHom.map_det σ (basM H')
  rw [AlgHom.mapMatrix_apply] at this
  rw [← this]
  exact (map_ne_zero σ).mpr hP
end GlobalTheory.ThK.UnipMat
