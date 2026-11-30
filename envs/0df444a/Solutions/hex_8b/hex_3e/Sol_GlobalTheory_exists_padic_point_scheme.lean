-- Prove2me | solution 1 for GlobalTheory.exists_padic_point_scheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:19.108217+00:00
-- url     : https://prove2.me/submissions/f982fb0e-c57d-47a2-b997-10b17dc33bd0

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_6c.hex_72.Thm_GlobalTheory_exists_padic_point_scheme_forall_ge
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution {Z : Scheme.{0}} [IsIntegral Z]
    (π : Z ⟶ Spec (.of ℤ)) [Flat π] [LocallyOfFiniteType π] {z : Z} (hz : IsClosed ({z} : Set Z))
    (hp : (p : Z.residueField z) = 0) (U : Z.Opens) (hU : (U : Set Z).Nonempty) :
    ∃ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] K)
      (y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z),
        y (closedPoint (integralClosure ℤ_[p] K)) = z ∧ y (genericPoint _) ∈ U ∧
          π (y (genericPoint _)) = genericPoint _ := by
  obtain ⟨K, hK, H⟩ := exists_padic_point_scheme_forall_ge π hz hp U hU
  exact ⟨K, hK, H K le_rfl⟩
end GlobalTheory
