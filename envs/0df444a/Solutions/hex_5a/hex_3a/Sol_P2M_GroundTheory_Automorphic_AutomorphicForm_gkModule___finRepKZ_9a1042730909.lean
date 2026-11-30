-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___finRepKZ_9a1042730909
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:55:27.058414+00:00
-- url     : https://prove2.me/submissions/8f369226-4dea-4f99-bf96-bf5c48c6ff98

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Theorems.hex_66.hex_23.Thm_GroundTheory_Automorphic_AutomorphicForm_archCompactRepKZ_finRepKZ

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
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (k : archCompact K n) (h : AdelicGLn.FiniteAdelicGL K n)
    (v : smoothKZ K n) :
    (gkModule K n).σ k (finRepKZ K n h v) = finRepKZ K n h ((gkModule K n).σ k v) :=
  archCompactRepKZ_finRepKZ k h v
end GroundTheory.Automorphic.AutomorphicForm
