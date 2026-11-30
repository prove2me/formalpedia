-- Prove2me | solution 1 for ScenarioApproach.EmpiricalCosts.measure_eq_of_moments_cube
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T06:50:46.970989+00:00
-- url     : https://prove2.me/submissions/e786e645-41db-4ed4-b8fd-c49e9977ac9b

import Mathlib

namespace ScenarioApproach.EmpiricalCosts

open MeasureTheory
open scoped BoundedContinuousFunction

/-- Moment determinacy on the unit cube: two probability measures on `ℝ^K` concentrated on
`[0,1]^K` with the same mixed moments are equal. -/
theorem measure_eq_of_moments_cube_aux {K : ℕ} (μ ν : Measure (Fin K → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1)
    (hν : ν (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1)
    (h : ∀ (M : ℕ) (a : Fin M → Fin K), ∫ x, ∏ j, x (a j) ∂μ = ∫ x, ∏ j, x (a j) ∂ν) :
    μ = ν := by
  classical
  let f : (Fin K → ℝ) → (Fin K → unitInterval) :=
    fun x i => Set.projIcc (0:ℝ) 1 zero_le_one (x i)
  have hf : Continuous f := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  let g : (Fin K → unitInterval) → (Fin K → ℝ) := fun y i => (y i : ℝ)
  have hg : Continuous g :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hS : MeasurableSet (Set.univ.pi fun _ : Fin K => Set.Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hae : ∀ ρ : Measure (Fin K → ℝ), IsProbabilityMeasure ρ →
      ρ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1 → ∀ᵐ x ∂ρ, g (f x) = x := by
    intro ρ _ h1
    have h0 : ρ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)ᶜ = 0 := (prob_compl_eq_zero_iff hS).2 h1
    filter_upwards [mem_ae_iff.2 h0] with x hx
    funext i
    exact congrArg Subtype.val (Set.projIcc_of_mem _ (hx i (Set.mem_univ i)))
  have hrec : ∀ ρ : Measure (Fin K → ℝ), IsProbabilityMeasure ρ →
      ρ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1 → (ρ.map f).map g = ρ := by
    intro ρ hρ h1
    rw [Measure.map_map hg.measurable hf.measurable]
    exact (Measure.map_congr (f := g ∘ f) (g := id) (hae ρ hρ h1)).trans Measure.map_id
  suffices hP : μ.map f = ν.map f by
    rw [← hrec μ inferInstance hμ, ← hrec ν inferInstance hν, hP]
  -- coordinates as bounded continuous functions
  let coord : Fin K → (Fin K → unitInterval) →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y => (y i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩
  have coord_apply : ∀ i y, coord i y = (y i : ℝ) := fun _ _ => rfl
  let S : Subalgebra ℝ ((Fin K → unitInterval) →ᵇ ℝ) := Algebra.adjoin ℝ (Set.range coord)
  let A : StarSubalgebra ℝ ((Fin K → unitInterval) →ᵇ ℝ) :=
    { S with
      star_mem' := by
        intro a ha
        have : star a = a := by
          ext x
          simp
        rw [this]; exact ha }
  have hmono : ∀ (M : ℕ) (a : Fin M → Fin K),
      ∫ y, (∏ j, coord (a j)) y ∂(μ.map f) = ∫ y, (∏ j, coord (a j)) y ∂(ν.map f) := by
    intro M a
    have key : ∀ ρ : Measure (Fin K → ℝ), IsProbabilityMeasure ρ →
        ρ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1 →
        ∫ y, (∏ j, coord (a j)) y ∂(ρ.map f) = ∫ x, ∏ j, x (a j) ∂ρ := by
      intro ρ hρ h1
      rw [integral_map hf.aemeasurable
        (∏ j, coord (a j)).continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hae ρ hρ h1] with x hx
      rw [BoundedContinuousFunction.prod_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [coord_apply]
      exact congrFun hx (a j)
    rw [key μ inferInstance hμ, key ν inferInstance hν, h]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    refine ⟨coord i, ?_, ?_⟩
    · simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
        SetLike.mem_coe, exists_exists_and_eq_and]
      exact ⟨coord i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩
    · simpa [coord_apply] using fun h' => hi (Subtype.ext h')
  · intro φ hφ
    have hφ' : φ ∈ Subalgebra.toSubmodule S := hφ
    rw [Algebra.adjoin_eq_span] at hφ'
    clear hφ
    have hcl : ∀ x ∈ Submonoid.closure (Set.range coord),
        ∃ (M : ℕ) (a : Fin M → Fin K), x = ∏ j, coord (a j) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨1, fun _ => i, by simp⟩
      | one => exact ⟨0, Fin.elim0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨M, a, rfl⟩ := hx
        obtain ⟨N, b, rfl⟩ := hy
        refine ⟨M + N, Fin.append a b, ?_⟩
        rw [Fin.prod_univ_add]
        simp
    induction hφ' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, a, rfl⟩ := hcl x hx
      exact hmono M a
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (x.integrable _) (y.integrable _),
        integral_add (x.integrable _) (y.integrable _), hx, hy]
    | smul r x _ hx =>
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]

end ScenarioApproach.EmpiricalCosts


theorem solution {K : ℕ} (μ ν : MeasureTheory.Measure (Fin K → ℝ))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : μ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1)
    (hν : ν (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1)
    (h : ∀ (M : ℕ) (a : Fin M → Fin K),
      ∫ x, ∏ j, x (a j) ∂μ = ∫ x, ∏ j, x (a j) ∂ν) :
    μ = ν :=
  ScenarioApproach.EmpiricalCosts.measure_eq_of_moments_cube_aux μ ν hμ hν h
