-- Prove2me | solution 1 for LIPAlgorithm.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:42:59.78645+00:00
-- url     : https://prove2.me/submissions/df3c24dd-b40d-4e35-80a4-f6836a8cf151

import Mathlib
import Definitions.hex_e7.hex_ab.Def_LIPAlgorithm_heatDelta

open LIPAlgorithm

namespace P2M_7a4f6042

/-- The Gaussian `ρ_s` is summable over any discrete subgroup of `ℝⁿ`. -/
theorem summable_rho {n : ℕ} (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M]
    (s : ℝ) (hs : 0 < s) :
    Summable fun y : M => RegevLWE.GaussConv.rho s (y : EuclideanSpace ℝ (Fin n)) := by
  set k : ℕ := Module.finrank ℤ M + 1 with hk
  set a : ℝ := Real.pi / s ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have hsum1 : Summable fun z : M => ‖z‖⁻¹ ^ (2 * k) :=
    ZLattice.summable_norm_pow_inv M (2 * k) (by omega)
  have hsum2 : Summable fun z : M => (if z = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : M) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun z => (Real.exp_pos _).le) (fun z => ?_)
    ((hsum1.mul_left ((k.factorial : ℝ) / a ^ k)).add hsum2)
  by_cases hz : z = 0
  · subst hz
    simp [RegevLWE.GaussConv.rho]
  · simp only [hz, if_false, add_zero]
    have hz' : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      intro h; apply hz; exact Subtype.ext h
    set t : ℝ := ‖(z : EuclideanSpace ℝ (Fin n))‖ with ht
    have htpos : 0 < t := norm_pos_iff.mpr hz'
    have hnorm : ‖z‖ = t := rfl
    rw [hnorm]
    have h1 := Real.pow_div_factorial_le_exp (x := a * t ^ 2) (by positivity) k
    have hx : 0 < (a * t ^ 2) ^ k / (k.factorial : ℝ) := by positivity
    calc RegevLWE.GaussConv.rho s (z : EuclideanSpace ℝ (Fin n))
        = (Real.exp (a * t ^ 2))⁻¹ := by
          rw [← Real.exp_neg]
          unfold RegevLWE.GaussConv.rho
          congr 1
          rw [ha_def, ht]
          ring
      _ ≤ ((a * t ^ 2) ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ hx h1
      _ = (k.factorial : ℝ) / a ^ k * t⁻¹ ^ (2 * k) := by
          rw [inv_div, inv_pow, mul_pow, ← pow_mul, div_mul_eq_div_div]
          ring

/-- The dual of a full-rank lattice is discrete. -/
theorem discrete_dual {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    [IsZLattice ℝ L] : DiscreteTopology (RegevLWE.GaussConv.dual L) := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let b' := b.ofZLatticeBasis ℝ L
  have hnd : (innerₗ (EuclideanSpace ℝ (Fin n))).Nondegenerate :=
    ⟨fun x hx => by simpa using hx x, fun y hy => by simpa using hy y⟩
  have h : RegevLWE.GaussConv.dual L =
      Submodule.span ℤ (Set.range (LinearMap.BilinForm.dualBasis
        (innerₗ (EuclideanSpace ℝ (Fin n))) hnd b')) := by
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) _ hnd b',
      b.ofZLatticeBasis_span ℝ L]
  rw [h]
  infer_instance

end P2M_7a4f6042

open P2M_7a4f6042 in
theorem solution (n : ℕ) (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ)
    (hn : 1 ≤ n) (hs : 0 < s) (K : Set (RegevLWE.GaussConv.dual L)) :
    ∑' x : RegevLWE.GaussConv.dual L,
        K.indicator (fun x => collisionScale L s *
          RegevLWE.Hyperplane.discreteGaussian (RegevLWE.GaussConv.dual L) s x ^ 2) x =
      gaussProb L (s / Real.sqrt 2) K := by
  have := discrete_dual L
  set R : ℝ := RegevLWE.Hyperplane.rhoLattice s (RegevLWE.GaussConv.dual L) with hR
  set R2 : ℝ := RegevLWE.Hyperplane.rhoLattice (s / Real.sqrt 2) (RegevLWE.GaussConv.dual L)
    with hR2
  have hsumm := summable_rho (RegevLWE.GaussConv.dual L) s hs
  have hRpos : 0 < R := by
    have h0 : RegevLWE.GaussConv.rho s ((0 : RegevLWE.GaussConv.dual L) : E n) ≤ R :=
      hsumm.le_tsum 0 (fun j _ => (Real.exp_pos _).le)
    have h1 : RegevLWE.GaussConv.rho s ((0 : RegevLWE.GaussConv.dual L) : E n) = 1 := by
      simp [RegevLWE.GaussConv.rho]
    linarith
  have hrho2 : ∀ y : E n, RegevLWE.GaussConv.rho s y ^ 2 =
      RegevLWE.GaussConv.rho (s / Real.sqrt 2) y := by
    intro y
    unfold RegevLWE.GaussConv.rho
    rw [← Real.exp_nat_mul]
    congr 1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    push_cast
    ring
  have hdg2 : ∀ y : RegevLWE.GaussConv.dual L,
      RegevLWE.Hyperplane.discreteGaussian (RegevLWE.GaussConv.dual L) s y ^ 2 =
        RegevLWE.GaussConv.rho (s / Real.sqrt 2) (y : E n) / R ^ 2 := by
    intro y
    unfold RegevLWE.Hyperplane.discreteGaussian
    rw [div_pow, hrho2]
  have hcs : collisionScale L s = R ^ 2 / R2 := by
    unfold collisionScale
    simp_rw [hdg2]
    rw [tsum_div_const, inv_div]
    rfl
  have hfun : (fun x : RegevLWE.GaussConv.dual L => collisionScale L s *
      RegevLWE.Hyperplane.discreteGaussian (RegevLWE.GaussConv.dual L) s x ^ 2) =
      RegevLWE.Hyperplane.discreteGaussian (RegevLWE.GaussConv.dual L) (s / Real.sqrt 2) := by
    funext x
    rw [hdg2, hcs]
    unfold RegevLWE.Hyperplane.discreteGaussian
    rw [← hR2]
    have hR' : R ^ 2 ≠ 0 := pow_ne_zero 2 hRpos.ne'
    rw [div_mul_div_comm, mul_comm (R ^ 2), mul_div_mul_right _ _ hR']
  rw [gaussProb, hfun]
