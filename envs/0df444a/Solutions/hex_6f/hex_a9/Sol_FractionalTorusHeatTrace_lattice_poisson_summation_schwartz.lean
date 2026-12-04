-- Prove2me | solution 1 for FractionalTorusHeatTrace.lattice_poisson_summation_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T10:00:29.736404+00:00
-- url     : https://prove2.me/submissions/7d866bf1-be9b-4d0e-9011-12f4150b89d9

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_4b.hex_f1.Thm_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
import Theorems.hex_06.hex_f4.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_covolume_inv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open FractionalTorusHeatTrace MeasureTheory Module
open scoped FourierTransform SchwartzMap

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' k : dualLattice Λ, f (k : EuclideanSpace ℝ (Fin d)) =
      (torusCovolume Λ : ℂ) *
        ∑' n : Λ, 𝓕 f (n : EuclideanSpace ℝ (Fin d)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hdisc, hlat, hcov⟩ := dualLattice_isZLattice_and_covolume_inv d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdisc
  have : IsZLattice ℝ (dualLattice Λ) := hlat
  have h_nondeg : (innerₗ E).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact inner_self_eq_zero.mp (hx x)
    · exact inner_self_eq_zero.mp (hy y)
  have h_poisson := ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
    (volume : Measure E) (innerₗ E) h_nondeg (dualLattice Λ) f 0
  simp only [zero_add, map_zero, LinearMap.zero_apply, AddChar.map_zero_eq_one,
    Circle.coe_one, mul_one] at h_poisson
  have hcov_eq : (ZLattice.covolume (dualLattice Λ) volume : ℂ)⁻¹ = (torusCovolume Λ : ℂ) := by
    change (torusCovolume (dualLattice Λ) : ℂ)⁻¹ = (torusCovolume Λ : ℂ)
    rw [hcov]
    norm_cast
    exact inv_inv (torusCovolume Λ)
  have h_dual_dual : LinearMap.BilinForm.dualSubmodule (innerₗ E).flip (dualLattice Λ) = Λ := by
    have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
    have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
    let b₀ := Module.Free.chooseBasis ℤ Λ
    let B₀ := b₀.ofZLatticeBasis ℝ Λ
    have hΛ_span : Submodule.span ℤ (Set.range B₀) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
    rw [flip_innerₗ]
    change LinearMap.BilinForm.dualSubmodule (innerₗ E) (LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ) = Λ
    rw [← hΛ_span]
    exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis
      (B := innerₗ E) h_nondeg ⟨fun x y => real_inner_comm y x⟩ B₀
  have h_sum_eq :
      ∑' y : LinearMap.BilinForm.dualSubmodule (LinearMap.BilinForm.flip (innerₗ E)) (dualLattice Λ),
        VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) f y =
      ∑' n : Λ, (𝓕 f) (n : E) := by
    let e : Λ ≃ LinearMap.BilinForm.dualSubmodule (LinearMap.BilinForm.flip (innerₗ E)) (dualLattice Λ) :=
      Equiv.setCongr (congrArg SetLike.coe h_dual_dual.symm)
    rw [← e.tsum_eq]
    refine tsum_congr fun n => ?_
    change VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) f (n : E) = (𝓕 f) (n : E)
    rw [SchwartzMap.fourier_coe]
    rfl
  rw [h_poisson, hcov_eq, h_sum_eq]
