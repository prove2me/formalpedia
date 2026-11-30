-- Prove2me | solution 1 for GlobalTheory.QCoh.shortExact_map_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:28.106549+00:00
-- url     : https://prove2.me/submissions/b7b44a26-897c-4d33-8bb7-25e72a61604f

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Theorems.hex_aa.hex_7e.Thm_GlobalTheory_QCoh_exact_map_pullback
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_QCoh_mono_pullback_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X Y : Scheme.{u}} {F F' : X.Modules}
variable (f : X ⟶ Y)
namespace GlobalTheory.QCoh
theorem _root_.solution [Flat f] {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] :
    (S.map (Scheme.Modules.pullback f)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact ShortComplex.ShortExact.mk' (exact_map_pullback f hS.exact).1 (mono_pullback_map f S.f)
    (exact_map_pullback f hS.exact).2
end GlobalTheory.QCoh
