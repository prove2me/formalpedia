-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.nonempty_adelicDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:42:08.457865+00:00
-- url     : https://prove2.me/submissions/53fdfed1-23e7-4b28-ad52-fd3f0720fa3d

import Mathlib
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Theorems.hex_87.hex_2d.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_isAdmissible
import Theorems.hex_f4.hex_0a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRep_nonempty_adelicDecomposition
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_nonempty_adelicDecomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory CuspidalSpectrum Polynomial UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (π : CuspidalAutomorphicRepresentation K n) :
    Nonempty (AdelicDecomposition π.toModule) :=
  AutomorphicForm.nonempty_adelicDecomposition π.toModule π.isIrreducible π.isAdmissible
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
