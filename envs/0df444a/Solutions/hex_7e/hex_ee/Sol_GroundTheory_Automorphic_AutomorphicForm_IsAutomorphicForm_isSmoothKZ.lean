-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.isSmoothKZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:26.349595+00:00
-- url     : https://prove2.me/submissions/361fdbdd-c1e3-400b-b1c8-d55ff416017d

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_29.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_isAutomorphicForm_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
namespace IsAutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ) :
    IsSmoothKZ φ :=
  (isAutomorphicForm_iff.1 hφ).1
end IsAutomorphicForm
end GroundTheory.Automorphic.AutomorphicForm
