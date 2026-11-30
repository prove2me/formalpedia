-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.archLift_unipReal_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:20.869134+00:00
-- url     : https://prove2.me/submissions/5c9c1083-809d-4338-8154-51c3b6467f79

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Theorems.hex_cd.hex_a1.Thm_GroundTheory_Automorphic_GL2Classical_unipReal_mul_borelGL
import Theorems.hex_4b.hex_ac.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL_pos
import Theorems.hex_9a.hex_3b.Thm_GroundTheory_Automorphic_GL2Classical_eq_borelGL_mul_kGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (F : ℍ → ℂ) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) (t : ℝ) :
    archLift k F (unipReal t * h) =
      (denom h ((UpperHalfPlane.I : ℍ) : ℂ) / (‖denom h ((UpperHalfPlane.I : ℍ) : ℂ)‖ : ℂ)) ^ (-k) *
        ((Real.sqrt (h • UpperHalfPlane.I).im : ℂ) ^ k * F (t +ᵥ (h • UpperHalfPlane.I))) := by
  conv_lhs => rw [eq_borelGL_mul_kGL hpos, ← mul_assoc, unipReal_mul_borelGL]
  rw [archLift_mul_kGL k F (det_borelGL_pos _), archLift_borelGL, vadd_im]
end GroundTheory.Automorphic.GL2Classical
