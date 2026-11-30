-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.continuous_trHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:48.061115+00:00
-- url     : https://prove2.me/submissions/326965bf-6143-42d0-a2c7-04f4778b20e8

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
import Theorems.hex_d9.hex_7a.Thm_GroundTheory_Automorphic_Anisotropic_continuous_resHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
local notation "𝒩" => Fintype.card (ι × κ)
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution : Continuous (trHom (ι := ι) b R) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (continuous_resHom b R).comp Units.continuous_coe_inv.matrix_transpose
  · exact (continuous_resHom b R).comp Units.continuous_val.matrix_transpose
end GroundTheory.Automorphic.Anisotropic
