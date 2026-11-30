-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.conj_unipFin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:46:07.06908+00:00
-- url     : https://prove2.me/submissions/2f19bd25-cfaf-45cd-bee1-432d626ec129

import Mathlib
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_1c.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Periodic
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Theorems.hex_71.hex_55.Thm_GroundTheory_Automorphic_GL2Classical_unipMatrix_eval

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
theorem _root_.solution (w : FiniteAdelicGL ℚ 2) (y : 𝔸f) (i j : Fin 2) :
    ((w⁻¹ * unipFin y * w : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) i j =
      (1 : Matrix (Fin 2) (Fin 2) 𝔸f) i j +
        y * (((w⁻¹ : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) i 0 *
          (w : Matrix (Fin 2) (Fin 2) 𝔸f) 1 j) := by
  have hVW : ((w⁻¹ : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) * (w : Matrix (Fin 2) (Fin 2) 𝔸f) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hij := congrFun (congrFun hVW i) j
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hij
  obtain ⟨u00, u01, u10, u11⟩ := unipMatrix_eval y
  rw [Units.val_mul, Units.val_mul]
  change (((w⁻¹ : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) *
    unipMatrix (n := 2) (r := 1) (fun _ => y) * (w : Matrix (Fin 2) (Fin 2) 𝔸f)) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Fin.sum_univ_two, u00, u01, u10, u11]
  linear_combination hij
end GroundTheory.Automorphic.GL2Classical
