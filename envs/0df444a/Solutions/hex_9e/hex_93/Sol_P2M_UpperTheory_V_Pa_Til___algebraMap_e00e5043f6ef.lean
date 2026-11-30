-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_Til___algebraMap_e00e5043f6ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:23:34.158347+00:00
-- url     : https://prove2.me/submissions/4e97bedf-2522-4b28-a45d-7c99ebf84b82

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Pa
open UpperTheory.V.Pa.Til
variable (O O' R : Type) [CommRing O] [CommRing O'] [Algebra O O'] [CommRing R] [Algebra O R]
namespace UpperTheory.V.Pa.Til
theorem _root_.solution (a : O) : ι O O' R (algebraMap O R a) = algebraMap O' (Til O O' R) (algebraMap O O' a) := by
  have h : algebraMap O' (Til O O' R) (algebraMap O O' a) = C O O' R (algebraMap O' (O' ⊗[O] R) (algebraMap O O' a)) :=
    PowerSeries.algebraMap_apply
  rw [h, ← IsScalarTower.algebraMap_apply]
  exact congrArg (C O O' R) ((Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R).commutes a)
end UpperTheory.V.Pa.Til
