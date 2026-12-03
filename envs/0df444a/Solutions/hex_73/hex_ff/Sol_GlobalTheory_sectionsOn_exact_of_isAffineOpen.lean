-- Prove2me | solution 1 for GlobalTheory.sectionsOn.exact_of_isAffineOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:09.176145+00:00
-- url     : https://prove2.me/submissions/a5112a98-6f5d-4a36-9d71-813d34c9ce87

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_0a.hex_10.Thm_GlobalTheory_QCoh_exact_app_of_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
namespace GlobalTheory
namespace sectionsOn
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.Exact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Exact (sectionsOn.map R S.f U) (sectionsOn.map R S.g U) :=
  QCoh.exact_app_of_exact hS hU
end sectionsOn
end GlobalTheory
