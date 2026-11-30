-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.continuous_rmat_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:16:45.770379+00:00
-- url     : https://prove2.me/submissions/08d47804-119a-49e4-97f3-516d2fd846d9

import Mathlib
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
attribute [local instance] adeleTensorTopology
attribute [local instance] isModuleTopology_adeleTensor
attribute [local instance] isTopologicalRing_adeleTensor
variable {K D}
variable [FiniteDimensional K D] {d : ℕ} (b : Basis (Fin d) K D)
attribute [local instance] t2Space_adeleTensor
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution : Continuous (rmat b 𝔸[K]) :=
  continuous_pi fun _ => continuous_pi fun l => (continuous_apply l).comp
    ((continuous_coords_adele b).comp (continuous_const.mul continuous_id))
end GroundTheory.Automorphic.Anisotropic
