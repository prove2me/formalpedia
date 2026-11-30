-- Prove2me | solution 1 for GlobalTheory.AdmClasses.not_isUnit_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:16:07.424109+00:00
-- url     : https://prove2.me/submissions/8cba7d92-d30e-4159-9a88-ab49700ab193

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace GlobalTheory.AdmClasses
theorem _root_.solution (l : ℕ) [Fact l.Prime] (LL : FinExt l) : ¬ IsUnit ((l : ℕ) : ↥(OL LL)) := by
  intro hu
  obtain ⟨⟨hD, hV, -⟩, hfd, -, -, -, -⟩ := (GlobalTheory.LocalIntegers.good_integers l LL).1
  have := hD
  have := hV
  have := hfd

  have hunit : ∀ b : ℤ_[l], b ≠ 0 → IsUnit (algebraMap ℤ_[l] ↥(OL LL) b) := by
    intro b hb
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb PadicInt.irreducible_p
    rw [map_mul, map_pow, map_natCast]
    exact (u.isUnit.map _).mul (hu.pow k)

  have hmem : ∀ x : ℚ_[l], algebraMap ℚ_[l] ↥LL.1 x ∈ OL LL := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[l]) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbQ : algebraMap ℤ_[l] ℚ_[l] b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])).mpr hb0
    obtain ⟨v, hv⟩ := hunit b hb0
    have key : algebraMap ℚ_[l] ↥LL.1 (algebraMap ℤ_[l] ℚ_[l] a / algebraMap ℤ_[l] ℚ_[l] b) =
        ((algebraMap ℤ_[l] ↥(OL LL) a * ↑v⁻¹ : ↥(OL LL)) : ↥LL.1) := by
      refine mul_right_cancel₀ ((map_ne_zero (algebraMap ℚ_[l] ↥LL.1)).mpr hbQ) ?_
      rw [← map_mul, div_mul_cancel₀ _ hbQ, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      have e2 : algebraMap ℤ_[l] ↥LL.1 b = ((algebraMap ℤ_[l] ↥(OL LL) b : ↥(OL LL)) : ↥LL.1) := rfl
      have e3 : algebraMap ℤ_[l] ↥LL.1 a = ((algebraMap ℤ_[l] ↥(OL LL) a : ↥(OL LL)) : ↥LL.1) := rfl
      rw [e2, e3, ← hv]
      norm_cast
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [key]
    exact Subtype.property _

  let A : Subalgebra ℚ_[l] ↥LL.1 := { (OL LL).toSubsemiring with algebraMap_mem' := hmem }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ↥(OL LL)
  have hinv : (ϖ : ↥LL.1)⁻¹ ∈ OL LL :=
    A.inv_mem_of_algebraic (x := ⟨ϖ, ϖ.2⟩) (Algebra.IsAlgebraic.isAlgebraic _)
  have hne : (ϖ : ↥LL.1) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩)
end GlobalTheory.AdmClasses
