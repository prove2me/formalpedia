-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul___0e7a33d84152
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:46.456993+00:00
-- url     : https://prove2.me/submissions/8fac6de3-6994-4afc-a2be-05a46c54432d

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (M : h.GKModule K V) (k : K) (Y : h.lieSubalgebra) :
    M.σ k * M.ρ Y = M.ρ (h.AdLie (k : G) Y) * M.σ k :=
  LinearMap.ext fun v => M.map_ρ k (h.ofLie Y) v
end GroundTheory.Automorphic.UnitaryAdmissible
