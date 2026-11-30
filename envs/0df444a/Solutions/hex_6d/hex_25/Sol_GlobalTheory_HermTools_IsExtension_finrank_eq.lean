-- Prove2me | solution 1 for GlobalTheory.HermTools.IsExtension.finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:24.48827+00:00
-- url     : https://prove2.me/submissions/c241ac3a-ecbe-4ae3-9380-636a3b723cf2

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module E V'] {j : K →+* E}
variable {ι : V →ₛₗ[j] V'} (hι : IsExtension ι)
variable [FiniteDimensional K V]
include hι
namespace GlobalTheory.HermTools
namespace IsExtension
theorem _root_.solution : Module.finrank E V' = Module.finrank K V :=
  (Module.finrank_eq_card_basis (hι.basis (Module.finBasis K V))).trans (Fintype.card_fin _)
end IsExtension
end GlobalTheory.HermTools
