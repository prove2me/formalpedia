-- Prove2me | solution 1 for Nikodym.LowerBound.homogeneousComponent_eq_zero_of_aeval_mem_sup_pow_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:41:31.50414+00:00
-- url     : https://prove2.me/submissions/672e8db5-30e1-4770-8223-5ff24b18d9a4

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Theorems.hex_75.hex_69.Thm_Nikodym_LowerBound_mk_aeval
import Theorems.hex_8a.hex_c0.Thm_Nikodym_LowerBound_isHomogeneous_aeval_of_forall_isHomogeneous_one
import Theorems.hex_1f.hex_00.Thm_Nikodym_LowerBound_mem_pow_idealOfVars_of_isHomogeneous
import Theorems.hex_d8.hex_0e.Thm_Nikodym_LowerBound_mem_tangentIdeal_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
namespace Nikodym.LowerBound
theorem _root_.solution
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hinj : Function.Injective
      (aeval (fun i ↦ Ideal.Quotient.mk (tangentIdeal I) (y i)) :
        MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K ⧸ tangentIdeal I))
    {r : ℕ} {G : MvPolynomial (Fin s) K} (hG : G.totalDegree < r)
    (h : aeval y G ∈ I ⊔ idealOfVars (Fin d) K ^ r) (m : ℕ) :
    ∀ n < m, homogeneousComponent n G = 0 := by
  classical
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    suffices hm0 : homogeneousComponent m G = 0 by
      intro n hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact ih n hn
      · exact hm0
    by_cases hm : G.totalDegree < m
    · exact homogeneousComponent_eq_zero m G hm
    have hmem : m ∈ Finset.range (G.totalDegree + 1) := Finset.mem_range.mpr (by omega)
    have hsum : aeval y (homogeneousComponent m G) =
        aeval y G - ∑ i ∈ (Finset.range (G.totalDegree + 1)).erase m,
          aeval y (homogeneousComponent i G) := by
      rw [eq_sub_iff_add_eq, ← map_sum, ← map_add,
        Finset.add_sum_erase _ (fun i ↦ homogeneousComponent i G) hmem, sum_homogeneousComponent]
    have hrest : ∀ i ∈ (Finset.range (G.totalDegree + 1)).erase m,
        aeval y (homogeneousComponent i G) ∈ idealOfVars (Fin d) K ^ (m + 1) := by
      intro i hi
      rw [Finset.mem_erase] at hi
      rcases lt_or_gt_of_ne hi.1 with hi' | hi'
      · rw [ih i hi', map_zero]
        exact zero_mem _
      · exact Ideal.pow_le_pow_right hi' (mem_pow_idealOfVars_of_isHomogeneous
          (isHomogeneous_aeval_of_forall_isHomogeneous_one hy
            (homogeneousComponent_isHomogeneous i G)))
    have hFm : aeval y (homogeneousComponent m G) ∈ I ⊔ idealOfVars (Fin d) K ^ (m + 1) := by
      rw [hsum]
      refine Submodule.sub_mem _ ?_ (Ideal.mem_sup_right (Submodule.sum_mem _ hrest))
      have hle : I ⊔ idealOfVars (Fin d) K ^ r ≤ I ⊔ idealOfVars (Fin d) K ^ (m + 1) :=
        sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) I
      exact hle h
    have hJ : aeval y (homogeneousComponent m G) ∈ tangentIdeal I :=
      (mem_tangentIdeal_iff I (isHomogeneous_aeval_of_forall_isHomogeneous_one hy
        (homogeneousComponent_isHomogeneous m G))).mpr hFm
    apply hinj
    rw [map_zero, ← mk_aeval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hJ
end Nikodym.LowerBound
