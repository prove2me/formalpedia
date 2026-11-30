-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.infEmb_eq_realEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:21.731201+00:00
-- url     : https://prove2.me/submissions/ba188678-3809-462e-8a82-150b3be002d4

import Mathlib
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (e : archGroup ℚ 2) : infEmb ℚ 2 e = realEmb (archToReal e) := by
  apply (prodEquiv ℚ 2).injective
  rw [prodEquiv_infEmb, prodEquiv_realEmb]
  refine Prod.ext (Units.ext (Matrix.ext fun a b => ?_)) rfl
  exact (RationalIdeles.realEquiv.symm_apply_apply _).symm
end GroundTheory.Automorphic.GL2Classical
