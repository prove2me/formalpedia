-- Prove2me | solution 1 for GlobalTheory.exists_padic_point_forall_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:15:51.683708+00:00
-- url     : https://prove2.me/submissions/c450ae68-e8cf-4699-92d8-7c3b3402070b

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_51.hex_ef.Thm_GlobalTheory_exists_padic_point
import Theorems.hex_a2.hex_31.Thm_GlobalTheory_padic_point_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] (m : Ideal A) [m.IsMaximal] (hp : (p : A) ∈ m) {f : A} (hf : f ≠ 0) :
    ∃ K₀ : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K₀ ∧
      ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K], K₀ ≤ K →
        ∃ y : A →+* integralClosure ℤ_[p] K,
          (maximalIdeal (integralClosure ℤ_[p] K)).comap y = m ∧ y f ≠ 0 := by
  obtain ⟨K₀, hK₀, y, hy, hyf⟩ := exists_padic_point m hp hf
  refine ⟨K₀, hK₀, fun K _ h => ?_⟩
  obtain ⟨h1, h2⟩ := padic_point_comp (IntermediateField.inclusion h) y
  refine ⟨_, h1.trans hy, fun h0 => hyf ?_⟩
  rw [← RingHom.mem_ker, ← h2]
  exact h0
end GlobalTheory
