-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.prodEquiv_infEmb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:19.04348+00:00
-- url     : https://prove2.me/submissions/88519910-d464-4727-a093-beaca2abae72

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
theorem solution (x : archGroup K n) :
    AdelicGLn.prodEquiv K n (infEmb K n x) = ((archEquiv K n).symm x, 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
