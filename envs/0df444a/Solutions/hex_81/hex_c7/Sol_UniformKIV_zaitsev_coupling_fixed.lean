-- Prove2me | solution 1 for UniformKIV.zaitsev_coupling_fixed
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:55:54.519368+00:00
-- url     : https://prove2.me/submissions/336c4fbf-377f-4fd3-b630-819e3fcd3878
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_36.hex_27.Thm_UniformKIV_zaitsev_prokhorov
import Theorems.hex_68.hex_b0.Thm_UniformKIV_strassen_dudley_euclidean
import Theorems.hex_d5.hex_6e.Thm_UniformKIV_gaussian_cov_exists

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.ZCF

theorem glue {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X) (hf : Measurable f)
    (π0 : Measure (X × Y)) [IsProbabilityMeasure π0] (h1 : π0.map Prod.fst = P.map f) :
    ∃ π : Measure (Ω × Y), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧
      π.map Prod.snd = π0.map Prod.snd ∧
      ∀ B : Set (X × Y), MeasurableSet B → π {p | (f p.1, p.2) ∈ B} = π0 B := by
  set κ := π0.condKernel
  refine ⟨P ⊗ₘ (κ.comap f hf), inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · have hB : ∀ B : Set (X × Y), MeasurableSet B →
        (P ⊗ₘ (κ.comap f hf)) {p | (f p.1, p.2) ∈ B} = π0 B := by
      intro B hB
      have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
        (hf.comp measurable_fst).prodMk measurable_snd hB
      rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
      simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
      rw [Measure.fst, h1]
      exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
        (Kernel.measurable_kernel_prodMk_left hB) hf).symm
    ext t ht
    rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht]
    have := hB (Set.univ ×ˢ t) (MeasurableSet.univ.prod ht)
    simp only [Set.mem_prod, Set.mem_univ, true_and] at this
    rw [show Prod.snd ⁻¹' t = {p : Ω × Y | p.2 ∈ t} from rfl, this, Set.univ_prod]
  · intro B hB
    have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
      (hf.comp measurable_fst).prodMk measurable_snd hB
    rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
    simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
    rw [Measure.fst, h1]
    exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
      (Kernel.measurable_kernel_prodMk_left hB) hf).symm


end UniformKIV.ZCF

open UniformKIV.ZCF in
theorem solution :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      ∃ π : Measure ((Fin n → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
        IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
        (π {p | δ < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤
          C * (m : ℝ) ^ 2 * Real.exp (-(c * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a))) := by
  obtain ⟨C, c, hC, hc, hZ⟩ := UniformKIV.zaitsev_prokhorov
  refine ⟨2 * C, c / 2, by positivity, by positivity, ?_⟩
  intro m ρ _ a ha hmean n hn δ hδ
  obtain ⟨ν, hν⟩ := UniformKIV.gaussian_cov_exists ρ a ha
  haveI := hν.1
  set E := EuclideanSpace ℝ (Fin m)
  set S : (Fin n → E) → E := fun x => (Real.sqrt n)⁻¹ • ∑ i, x i with hSdef
  have hS : Measurable S := by rw [hSdef]; fun_prop
  set P := (Measure.pi fun _ : Fin n => ρ).map S with hPdef
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hS.aemeasurable
  set ε0 := C * (m : ℝ) ^ 2 * Real.exp (-(c * (δ / 2) * Real.sqrt n / ((m : ℝ) ^ 2 * a)))
    with hε0
  have hε00 : 0 ≤ ε0 := by positivity
  have hP : ∀ F : Set E, IsClosed F →
      (P F).toReal ≤ (ν (Metric.cthickening (δ / 2) F)).toReal + ε0 :=
    fun F hF => hZ m ρ a ha hmean ν hν n hn (δ / 2) (by positivity) F hF
  have hB : MeasurableSet {q : E × E | δ < ‖q.1 - q.2‖} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have key : ∀ γ : ℝ, 0 < γ → ∃ π : Measure ((Fin n → E) × E),
      IsProbabilityMeasure π ∧ π.map Prod.fst = Measure.pi (fun _ : Fin n => ρ) ∧
      IsGaussianWithCov (π.map Prod.snd) (∫ x, outer x x ∂ρ) ∧
      (π {p | δ < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖}).toReal ≤ ε0 + γ := by
    intro γ hγ
    obtain ⟨π0, hπ0p, hπ0f, hπ0s, hπ0t⟩ := UniformKIV.strassen_dudley_euclidean m P ν (δ / 2)
      ε0 (by positivity) hP δ (by linarith) γ hγ
    haveI := hπ0p
    obtain ⟨π, hπp, hπf, hπs, hπB⟩ := glue (Measure.pi fun _ : Fin n => ρ) S hS π0
      (by rw [hπ0f])
    refine ⟨π, hπp, hπf, by rw [hπs, hπ0s]; exact hν, ?_⟩
    have e' : π {p | δ < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖} =
        π0 {q : E × E | δ < ‖q.1 - q.2‖} := hπB _ hB
    rw [e']; exact hπ0t
  have hexp : ε0 * 2 =
      2 * C * (m : ℝ) ^ 2 * Real.exp (-(c / 2 * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a))) := by
    rw [hε0, show c * (δ / 2) = c / 2 * δ by ring]; ring
  rcases Nat.eq_zero_or_pos m with hm | hm
  · obtain ⟨π, h1, h2, h3, -⟩ := key 1 one_pos
    refine ⟨π, h1, h2, h3, ?_⟩
    have hnorm : ∀ x : E, ‖x‖ = 0 := by
      intro x; rw [EuclideanSpace.norm_eq]; subst hm; simp
    have : {p : (Fin n → E) × E | δ < ‖(Real.sqrt n)⁻¹ • ∑ i, p.1 i - p.2‖} = ∅ := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hnorm]; exact hδ.le
    rw [this, measure_empty, ENNReal.toReal_zero]
    positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hε0pos : 0 < ε0 := by
      rw [hε0]; exact mul_pos (mul_pos hC (pow_pos hm0 2)) (Real.exp_pos _)
    obtain ⟨π, h1, h2, h3, h4⟩ := key ε0 hε0pos
    exact ⟨π, h1, h2, h3, h4.trans (by rw [← hexp]; linarith)⟩
