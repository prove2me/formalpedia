-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isWeightLevel_of_mem_translateSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:12:41.612333+00:00
-- url     : https://prove2.me/submissions/cdd502a9-cc32-4e82-b808-22e653a16ca4

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Theorems.hex_d0.hex_2d.Thm_GroundTheory_Automorphic_GL2Classical_isLeftInvariant_of_mem_translateSpan
import Theorems.hex_32.hex_7b.Thm_GroundTheory_Automorphic_GL2Classical_right_kGL_of_mem_translateSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {ψ : AdelicGL ℚ 2 → ℂ} (hψ : ψ ∈ translateSpan (liftEquiv N k f : AdelicGL ℚ 2 → ℂ))
    (hK : ∀ u ∈ Gamma0Level N, finRightRep u ψ = ψ) : IsWeightLevel N k ψ :=
  ⟨isLeftInvariant_of_mem_translateSpan (liftEquiv N k f).2.isLeftInvariant hψ,
    fun g u hu => congrFun (hK u hu) g,
    right_kGL_of_mem_translateSpan (liftEquiv N k f).2.right_kGL hψ⟩
end GroundTheory.Automorphic.GL2Classical
