-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.gkfSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:15:45.107889+00:00
-- url     : https://prove2.me/submissions/5c87fe3c-ad3c-4b73-8de7-e0ebf7bd8498

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {φ : cuspForms ℚ 2} {W : Submodule ℂ (cuspForms ℚ 2)} (hW : IsGKFStable W) (hφ : φ ∈ W) :
    gkfSpan φ ≤ W :=
  sInf_le ⟨hW, hφ⟩
end GroundTheory.Automorphic.GL2Classical
