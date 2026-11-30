-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.LPolynomial_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:46.476144+00:00
-- url     : https://prove2.me/submissions/abd5eae7-ef21-4815-8c8f-303f8ebc6ae7

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Theorems.hex_75.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_LPolynomial_spec
import Theorems.hex_f7.hex_16.Thm_GroundTheory_Automorphic_GodementJacquet_dvd_of_inv_eq_laurent_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero n] [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {D : ℂ[X]} (hD0 : D ≠ 0)
    (hD : ∀ R ∈ zetaIdeal π μ, algebraMap ℂ[X] (RatFunc ℂ) D * R ∈ laurentSubalgebra) :
    LPolynomial π ∣ D := by
  obtain ⟨hP0, hP⟩ := LPolynomial_spec hπ μ
  have hmem : (algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial π))⁻¹ ∈ zetaIdeal π μ :=
    (hP _).2 ⟨1, one_mem _, by rw [one_div]⟩
  have hφD : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  refine dvd_of_inv_eq_laurent_div (by rw [hP0]; exact one_ne_zero) (hD _ hmem) ?_
  rw [mul_div_cancel_left₀ _ hφD]
end GroundTheory.Automorphic.GodementJacquet
