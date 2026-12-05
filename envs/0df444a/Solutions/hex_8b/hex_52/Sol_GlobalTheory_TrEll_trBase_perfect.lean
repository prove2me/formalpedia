-- Prove2me | solution 1 for GlobalTheory.TrEll.trBase_perfect
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:08.858097+00:00
-- url     : https://prove2.me/submissions/a9ea31a7-0c6d-4ad4-8423-403258c90d43

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_e9.hex_51.Thm_GlobalTheory_TrEll_algBase_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
theorem solution [NumberField E] (w : k ⊗[F] Fld P) (hw : ∀ y, trBase P k (w * y) = 0) : w = 0 := by
  classical
  let b := Module.finBasis E (Fld P)
  have hB := traceForm_nondegenerate E (Fld P)
  let d := (Algebra.traceForm E (Fld P)).dualBasis hB b
  have key : ∀ z : k ⊗[F] Fld P,
      ∑ i, algebraMap (k ⊗[F] E) (k ⊗[F] Fld P) (trBase P k (z * ((1 : k) ⊗ₜ b i))) * ((1 : k) ⊗ₜ d i) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [add_mul, map_add, Finset.sum_add_distrib, hu, hv]
    | tmul a l =>
      have hl : ∑ i, Algebra.trace E (Fld P) (l * b i) • d i = l := by
        conv_rhs => rw [← d.sum_repr l]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
      have e : ∀ i, algebraMap (k ⊗[F] E) (k ⊗[F] Fld P) (trBase P k (a ⊗ₜ l * ((1 : k) ⊗ₜ b i))) *
          ((1 : k) ⊗ₜ d i) = a ⊗ₜ (Algebra.trace E (Fld P) (l * b i) • d i) := by
        intro i
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        simp only [trBase, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply]
        rw [algBase_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.smul_def]
      simp_rw [e]
      rw [← TensorProduct.tmul_sum, hl]
  rw [← key w]
  exact Finset.sum_eq_zero fun i _ => by rw [hw, map_zero, zero_mul]
