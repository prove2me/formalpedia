-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.exists_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:42.542976+00:00
-- url     : https://prove2.me/submissions/e90759c6-8e13-4a81-8bb2-9770e412439a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_56.hex_8e.Thm_GlobalTheory_CompanionTheory_HeckeCosets_exists_cos
import Theorems.hex_ee.hex_c6.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_mem
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_CompanionTheory_HeckeCosets_det_cos
import Theorems.hex_4c.hex_fd.Thm_GlobalTheory_CompanionTheory_HeckeCosets_ord_det_eq_zero
import Theorems.hex_cb.hex_3f.Thm_GroundTheory_Automorphic_GodementSectionLocal_ord_det_eq_zero
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.HeckeCosets
theorem _root_.solution {ϖ₁ ϖ₂ : Fˣ} {B₁ B₂ : Finset F} (h₁ : Reps ϖ₁ B₁) (h₂ : Reps ϖ₂ B₂)
    {y : GL (Fin 2) F} (hy : y ∈ integralGL F 2) (i : Option B₁) :
    ∃ j : Option B₂, (cos ϖ₂ (j.map Subtype.val))⁻¹ * (y * cos ϖ₁ (i.map Subtype.val)) ∈
      integralGL F 2 := by
  refine exists_cos h₂ _ (fun a b => ?_) ?_
  · have hy1 := ((GLnLocal.mem_integralGL_iff F 2).1 hy).1
    have hc := cos_mem h₁ i
    change ((y : Matrix (Fin 2) (Fin 2) F) * (cos ϖ₁ (i.map Subtype.val) : Matrix (Fin 2) (Fin 2) F)) a b ∈ 𝒪[F]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hy1 _ _) (hc _ _)) (mul_mem (hy1 _ _) (hc _ _))
  · have hyd : (y : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
      (y.isUnit.map (Matrix.detMonoidHom (n := Fin 2) (R := F))).ne_zero
    rw [Units.val_mul, Matrix.det_mul, det_cos, ord_mul hyd ϖ₁.ne_zero, ord_det_eq_zero hy, h₁.1]
    norm_num
end GlobalTheory.CompanionTheory.HeckeCosets
