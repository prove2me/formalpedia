-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.plus_lowerMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:17:26.204803+00:00
-- url     : https://prove2.me/submissions/5a927bc7-448c-4099-b671-3533766a1b9a

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_06.hex_53.Thm_GroundTheory_Automorphic_GL2Classical_kgc_lowerMat
import Theorems.hex_da.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_lowerMat_kgc
import Theorems.hex_07.hex_9f.Thm_P2M_GroundTheory_Automorphic_GL2Classical_conj_ne_zero__d4f62fa32d52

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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (w : ℂ) (hw : w ≠ 0) :
    kgc w hw * lowerMat = ((w / starRingEnd ℂ w) • lowerMat) * kgc w hw := by
  rw [Matrix.smul_mul, lowerMat_kgc, smul_smul, div_mul_cancel₀ _ (conj_ne_zero' hw), kgc_lowerMat]
end GroundTheory.Automorphic.GL2Classical
