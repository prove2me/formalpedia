-- Prove2me | solution 1 for Formalism.L2.G.Model.scale_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:22:09.278767+00:00
-- url     : https://prove2.me/submissions/5a21ff4d-e5a2-4393-a0ce-d24b93ef2e75

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [Field K'] [Algebra R' K']
  (φ : R →+* R') (φK : K →+* K') (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
  {V V' : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K' V'] [Module R' V'] [IsScalarTower R' K' V']
  (ν : V →ₛₗ[φK] V') {I : Type} [Fintype I] (x : Module.Basis I K V) (x' : Module.Basis I K' V')
  (hx : ∀ i, x' i = ν (x i))
namespace Formalism.L2.G.Model
theorem _root_.solution {A : Submodule R V} {A' : Submodule R' V'} (h : ∀ y ∈ A, ν y ∈ A') (c : K) {y : V}
    (hy : y ∈ scale c A) : ν y ∈ scale (φK c) A' := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨ν z, h z hz, (map_smulₛₗ ν c z).symm⟩
end Formalism.L2.G.Model
