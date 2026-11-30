-- Prove2me | solution 1 for GlobalTheory.T.regular_topForm_pole_order_height_one_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:10:35.163499+00:00
-- url     : https://prove2.me/submissions/be3fc390-26f4-4643-bda7-f3e4603eda46

import Mathlib
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTopFormPoleOrderHeightOnePrime
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_8d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTopFormPoleOrderHeightOnePrimeStatement
import Theorems.hex_56.hex_02.Thm_GlobalTheory_PD_omB_top_coeff_iff_pole


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → Algebra.Smooth k B → ∀ τ : DR k K →ₗ[K] K, τ (ExteriorAlgebra.ιMulti K d fun j => D k K (algebraMap F K (u j))) = 1 → ∀ (Q : Ideal B), Q.IsPrime → Q.height = 1 → ∀ (t : A) (s : B) (e : ℕ), Irreducible t → 1 ≤ e → s ∈ Q → (∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) → (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ (r : K) * algebraMap F K t = a * s ^ e) → ∀ z : K, (∃ r : B, r ∉ Q ∧ ∃ y ∈ omB k K B d, τ y = r * z) ↔ ∃ c r : B, r ∉ Q ∧ (r : K) * s ^ (e - 1) * z = c := by
  first | (exact @GlobalTheory.PD.omB_top_coeff_iff_pole) | (exact GlobalTheory.PD.omB_top_coeff_iff_pole) | (intros; apply GlobalTheory.PD.omB_top_coeff_iff_pole  <;> assumption)
end _root_.GlobalTheory.T
