-- Prove2me | solution 1 for Nikodym.LowerBound.mk_homogeneousComponent_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:31:28.280977+00:00
-- url     : https://prove2.me/submissions/6b533133-61bc-48db-8e0a-69722981320a

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_38.hex_c5.Thm_Nikodym_LowerBound_algebraMap_eq_mk_aeval
import Theorems.hex_68.hex_0e.Thm_Nikodym_LowerBound_IsHomogeneousElem_mul


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J} {e : Fin Δ → ℕ}
    (hr : ∀ i, IsHomogeneousElem J (r i) (e i)) {G : MvPolynomial (Fin n) K}
    (hG : Ideal.Quotient.mk J G ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range r)) (t : ℕ) :
    Ideal.Quotient.mk J (homogeneousComponent t G) ∈
      Submodule.span (MvPolynomial (Fin s) K) (Set.range r) := by
  classical
  set M := Submodule.span (MvPolynomial (Fin s) K) (Set.range r) with hM
  choose Rr hRr hRr' using hr
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin s) K)).mp hG
  -- a representative of `mk J G` adapted to the grading
  set H : MvPolynomial (Fin n) K := ∑ i, ∑ δ ∈ Finset.range ((a i).totalDegree + 1),
    MvPolynomial.aeval y (homogeneousComponent δ (a i)) * Rr i with hH
  have hGH : Ideal.Quotient.mk J G = Ideal.Quotient.mk J H := by
    rw [← ha, hH, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, algebraMap_eq_mk_aeval halg, ← hRr' i, ← map_mul, ← Finset.sum_mul,
      ← map_sum, sum_homogeneousComponent]
  have hmem : Ideal.Quotient.mk J (homogeneousComponent t G) =
      Ideal.Quotient.mk J (homogeneousComponent t H) := by
    rw [Ideal.Quotient.eq] at hGH ⊢
    rw [← map_sub]
    exact homogeneousComponent_mem_of_mem hJh hGH t
  rw [hmem, hH, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun δ _ ↦ ?_
  have hhom : MvPolynomial.aeval y (homogeneousComponent δ (a i)) * Rr i ∈
      homogeneousSubmodule (Fin n) K (1 * δ + e i) :=
    ((homogeneousComponent_isHomogeneous δ (a i)).aeval y hy).mul (hRr i)
  rw [homogeneousComponent_of_mem hhom]
  split_ifs
  · rw [map_mul, hRr' i, ← algebraMap_eq_mk_aeval halg, ← Algebra.smul_def]
    exact M.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [map_zero]
    exact M.zero_mem
end Nikodym.LowerBound
