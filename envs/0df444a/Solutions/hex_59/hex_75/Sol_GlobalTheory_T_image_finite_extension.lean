-- Prove2me | solution 1 for GlobalTheory.T.image_finite_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:57:25.137485+00:00
-- url     : https://prove2.me/submissions/bbd0fd7d-f59f-41f3-83cc-097749ad65f3

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtension
import Mathlib
import Definitions.hex_92.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtensionStatement
import Theorems.hex_76.hex_37.Thm_GlobalTheory_exists_finiteDimensional_intermediateField_eq_range_fractionRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (ι : FractionRing O →+* PadicAlgCl l), (∀ z : ℤ_[l], ι (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (PadicAlgCl l) (z : ℚ_[l])) → ∃ L : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] L ∧ ∀ y, y ∈ L ↔ ∃ a, ι a = y := by
  first | exact @GlobalTheory.exists_finiteDimensional_intermediateField_eq_range_fractionRing | exact GlobalTheory.exists_finiteDimensional_intermediateField_eq_range_fractionRing | (intros; apply GlobalTheory.exists_finiteDimensional_intermediateField_eq_range_fractionRing <;> assumption)
end _root_.GlobalTheory.T
