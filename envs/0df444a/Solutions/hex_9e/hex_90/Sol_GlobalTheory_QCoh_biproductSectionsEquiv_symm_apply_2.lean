-- Prove2me | solution 2 for GlobalTheory.QCoh.biproductSectionsEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:42:57.982957+00:00
-- url     : https://prove2.me/submissions/afd12596-6c61-4669-93da-e8d1faac3707

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
theorem solution {ι : Type} [Fintype ι] (F : ι → X.Modules)
    [HasBiproduct F] (U : X.Opens) (s : ∀ i, Γ(F i, U)) :
    (biproductSectionsEquiv F U).symm s = ∑ i, (biproduct.ι F i).app U (s i) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
