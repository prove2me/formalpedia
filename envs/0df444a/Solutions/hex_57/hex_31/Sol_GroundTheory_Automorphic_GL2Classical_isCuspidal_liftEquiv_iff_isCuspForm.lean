-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isCuspidal_liftEquiv_iff_isCuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:45.164004+00:00
-- url     : https://prove2.me/submissions/b3fd6ff9-59c9-4285-b798-0e87ec1fc950

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
import Theorems.hex_4d.hex_1f.Thm_GroundTheory_Automorphic_GL2Classical_isCuspForm_of_isCuspidal_liftEquiv
import Theorems.hex_7e.hex_f0.Thm_GroundTheory_Automorphic_GL2Classical_isCuspidal_liftEquiv_cuspForm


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
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    IsCuspidal (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ↔ IsCuspForm f := by
  refine ⟨isCuspForm_of_isCuspidal_liftEquiv f, fun ⟨F, hF⟩ => ?_⟩
  have e : f.toSlashInvariantForm = F.toSlashInvariantForm := by
    subst hF
    rfl
  rw [e]
  exact isCuspidal_liftEquiv_cuspForm F
end GroundTheory.Automorphic.GL2Classical
