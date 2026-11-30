-- Prove2me | solution 1 for Nikodym.LowerBound.exists_eq_add_sum_mul_of_pow_idealOfVars_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:45:19.693602+00:00
-- url     : https://prove2.me/submissions/9eabe6e8-4744-459e-9018-600d396d3945

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_03.hex_90.Thm_Nikodym_LowerBound_IsHomogeneous_mem_pow_idealOfVars
import Theorems.hex_77.hex_70.Thm_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous_right
import Theorems.hex_a3.hex_fa.Thm_Nikodym_LowerBound_eq_top_of_sup_span_range_eq_top
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) {t : ℕ} (ht : N ≤ t)
    {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous t) :
    ∃ (G : MvPolynomial (Fin n) K) (H : Fin s → MvPolynomial (Fin n) K),
      G ∈ J ∧ (∀ i, (H i).IsHomogeneous (t - 1)) ∧ F = G + ∑ i, y i * H i := by
  have hFmem : F ∈ J ⊔ Ideal.span (Set.range y) :=
    hN (Ideal.pow_le_pow_right ht (IsHomogeneous.mem_pow_idealOfVars hF))
  obtain _ | t := t
  · -- degree `0`: then `N = 0`, so `J ⊔ (y) = ⊤` and `J = ⊤`.
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero ht
    subst hN0
    have hJtop : J = ⊤ := eq_top_of_sup_span_range_eq_top hJh hy (top_le_iff.mp (by simpa using hN))
    exact ⟨F, fun _ ↦ 0, hJtop ▸ Submodule.mem_top, fun _ ↦ isHomogeneous_zero _ _ _, by simp⟩
  · obtain ⟨G₀, hG₀, Z, hZ, hFZ⟩ := Submodule.mem_sup.mp hFmem
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hZ
    refine ⟨homogeneousComponent (t + 1) G₀, fun i ↦ homogeneousComponent t (c i),
      homogeneousComponent_mem_of_mem hJh hG₀ _, fun i ↦ homogeneousComponent_isHomogeneous _ _, ?_⟩
    have hsum : ∀ i, homogeneousComponent (t + 1) (c i • y i) =
        y i * homogeneousComponent t (c i) := fun i ↦ by
      rw [smul_eq_mul, homogeneousComponent_mul_of_isHomogeneous_right (hy i), mul_comm]
    calc F = homogeneousComponent (t + 1) F := (homogeneousComponent_eq_self hF).symm
      _ = homogeneousComponent (t + 1) G₀ + ∑ i, homogeneousComponent (t + 1) (c i • y i) := by
        rw [← hFZ, map_add, map_sum]
      _ = _ := by simp_rw [hsum]
end Nikodym.LowerBound
