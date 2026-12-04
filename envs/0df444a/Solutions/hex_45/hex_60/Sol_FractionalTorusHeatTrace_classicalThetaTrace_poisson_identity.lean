-- Prove2me | solution 1 for FractionalTorusHeatTrace.classicalThetaTrace_poisson_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T10:02:03.956963+00:00
-- url     : https://prove2.me/submissions/c3da0c6e-9a45-463f-bcd9-0a6937522cc7

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_06.hex_f4.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_covolume_inv
import Theorems.hex_75.hex_35.Thm_FractionalTorusHeatTrace_summable_exp_neg_mul_norm_sq_lattice
import Theorems.hex_6f.hex_a9.Thm_FractionalTorusHeatTrace_lattice_poisson_summation_schwartz
import Theorems.hex_2c.hex_7a.Thm_FractionalTorusHeatTrace_exists_schwartz_gaussian_fourier

set_option autoImplicit false

open FractionalTorusHeatTrace
open scoped FourierTransform SchwartzMap

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (s : ℝ) (hs : 0 < s) :
    Summable (fun k : dualLattice Λ =>
      Real.exp (-4 * Real.pi ^ 2 * s * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)) ∧
    Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * s))) ∧
    classicalThetaTrace Λ s = 1 + spectralNonzeroSum Λ s ∧
    classicalThetaTrace Λ s =
      torusCovolume Λ * (4 * Real.pi * s) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ s) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hdisc, hlat, _⟩ := dualLattice_isZLattice_and_covolume_inv d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdisc
  have : IsZLattice ℝ (dualLattice Λ) := hlat
  have hspec_sum : Summable (fun k : dualLattice Λ =>
      Real.exp (-4 * Real.pi ^ 2 * s * ‖(k : E)‖ ^ 2)) := by
    convert summable_exp_neg_mul_norm_sq_lattice d hd (dualLattice Λ)
      (4 * Real.pi ^ 2 * s) (by positivity) using 2 with k
    ring_nf
  have hspat_full_sum : Summable (fun n : Λ =>
      Real.exp (-‖(n : E)‖ ^ 2 / (4 * s))) := by
    convert summable_exp_neg_mul_norm_sq_lattice d hd Λ (1 / (4 * s)) (by positivity) using 2 with n
    ring_nf
  have hspat_sum : Summable (fun n : { n : Λ // (n : E) ≠ 0 } =>
      Real.exp (-‖(n : E)‖ ^ 2 / (4 * s))) :=
    hspat_full_sum.comp_injective (fun _ _ h => Subtype.ext h)
  have hzero_spec : classicalThetaTrace Λ s = 1 + spectralNonzeroSum Λ s := by
    unfold classicalThetaTrace spectralNonzeroSum
    rw [hspec_sum.tsum_eq_add_tsum_ite 0]
    have hk0 : Real.exp (-4 * Real.pi ^ 2 * s * ‖((0 : dualLattice Λ) : E)‖ ^ 2) = 1 := by simp
    rw [hk0]
    congr 1
    symm
    refine (tsum_subtype { k : dualLattice Λ | (k : E) ≠ 0 }
      (fun k : dualLattice Λ => Real.exp (-4 * Real.pi ^ 2 * s * ‖(k : E)‖ ^ 2))).trans
      (tsum_congr fun k => ?_)
    by_cases hk : k = 0
    · have hk' : (k : E) = 0 := by rw [hk]; rfl
      have hnot : k ∉ { k : dualLattice Λ | (k : E) ≠ 0 } := fun h => h hk'
      rw [Set.indicator_of_notMem hnot, if_pos hk]
    · have hk' : (k : E) ≠ 0 := fun h => hk (Subtype.ext h)
      rw [Set.indicator_of_mem hk', if_neg hk]
  have hzero_spat : (∑' n : Λ, Real.exp (-‖(n : E)‖ ^ 2 / (4 * s))) =
      1 + dualSpatialNonzeroSum Λ s := by
    unfold dualSpatialNonzeroSum
    rw [hspat_full_sum.tsum_eq_add_tsum_ite 0]
    have hn0 : Real.exp (-‖((0 : Λ) : E)‖ ^ 2 / (4 * s)) = 1 := by simp
    rw [hn0]
    congr 1
    symm
    refine (tsum_subtype { n : Λ | (n : E) ≠ 0 }
      (fun n : Λ => Real.exp (-‖(n : E)‖ ^ 2 / (4 * s)))).trans
      (tsum_congr fun n => ?_)
    by_cases hn : n = 0
    · have hn' : (n : E) = 0 := by rw [hn]; rfl
      have hnot : n ∉ { n : Λ | (n : E) ≠ 0 } := fun h => h hn'
      rw [Set.indicator_of_notMem hnot, if_pos hn]
    · have hn' : (n : E) ≠ 0 := fun h => hn (Subtype.ext h)
      rw [Set.indicator_of_mem hn', if_neg hn]
  have hpoisson : classicalThetaTrace Λ s =
      torusCovolume Λ * (4 * Real.pi * s) ^ (-(d : ℝ) / 2) *
        (1 + dualSpatialNonzeroSum Λ s) := by
    obtain ⟨G, hG, hFG⟩ := exists_schwartz_gaussian_fourier d (4 * Real.pi ^ 2 * s) (by positivity)
    have hP := lattice_poisson_summation_schwartz d hd Λ G
    have hL : (∑' k : dualLattice Λ, G (k : E)) = ((classicalThetaTrace Λ s : ℝ) : ℂ) := by
      unfold classicalThetaTrace
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      rw [hG]
      congr 1
      ring_nf
    have hR : (∑' n : Λ, 𝓕 G (n : E)) =
        (((4 * Real.pi * s) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ s) : ℝ) : ℂ) := by
      rw [← hzero_spat, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [hFG, ← Complex.ofReal_mul]
      congr 1
      have hpi : Real.pi / (4 * Real.pi ^ 2 * s) = (4 * Real.pi * s)⁻¹ := by
        field_simp
      have hpi2 : Real.pi ^ 2 / (4 * Real.pi ^ 2 * s) = (4 * s)⁻¹ := by
        field_simp
      rw [hpi, hpi2, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
      congr 2
      ring
    rw [hL, hR, ← Complex.ofReal_mul] at hP
    have hreal := Complex.ofReal_injective hP
    simpa [mul_assoc] using hreal
  exact ⟨hspec_sum, hspat_sum, hzero_spec, hpoisson⟩
