-- Prove2me | solution 1 for GlobalTheory.QCoh.support_eq_union_of_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:10:47.597351+00:00
-- url     : https://prove2.me/submissions/d879da1a-392c-4f82-8e0b-cde24e0903ed

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_68.hex_c6.Thm_GlobalTheory_QCoh_support_subset_of_mono
import Theorems.hex_d8.hex_8a.Thm_GlobalTheory_QCoh_support_subset_of_epi
import Theorems.hex_59.hex_8d.Thm_GlobalTheory_QCoh_support_subset_union_of_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
namespace GlobalTheory.QCoh
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    support S.X₂ = support S.X₁ ∪ support S.X₃ :=
  have := hS.mono_f
  have := hS.epi_g
  (support_subset_union_of_exact hS.exact).antisymm
    (Set.union_subset (support_subset_of_mono S.f) (support_subset_of_epi S.g))
end GlobalTheory.QCoh
