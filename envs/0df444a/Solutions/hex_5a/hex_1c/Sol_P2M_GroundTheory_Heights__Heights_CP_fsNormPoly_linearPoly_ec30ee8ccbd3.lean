-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_linearPoly_ec30ee8ccbd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:42:09.029544+00:00
-- url     : https://prove2.me/submissions/a540adb2-f54b-4feb-8c44-fe33c4935e90

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_bd.hex_99.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_mk_1175db4b37a3
import Theorems.hex_01.hex_39.Thm_P2M_GroundTheory_Heights__Heights_CP_eval_linearPoly_2b22d5e0786f
import Theorems.hex_eb.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_CP_linearPoly_mem_sections_degree_one_44d6f356f7b4
import Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_restrictForm_mk_6f39a1786965


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (x : CP N) :
    fsNormPoly 1 (linearPoly ℓ) x = fsNorm x (restrictForm ℓ x) := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [fsNormPoly_mk ((mem_homogeneousSubmodule _ _).mp (linearPoly_mem_sections_degree_one ℓ)) v hv,
      fsNorm_restrictForm_mk, eval_linearPoly, pow_one]
end GroundTheory.Heights₂.Heights.CP
