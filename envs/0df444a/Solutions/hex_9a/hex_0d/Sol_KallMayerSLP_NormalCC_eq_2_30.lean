-- Prove2me | solution 1 for KallMayerSLP.NormalCC.eq_2_30
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:57:25.781385+00:00
-- url     : https://prove2.me/submissions/8a41ccf6-be70-4e00-a838-0ff2493f954a

import Mathlib
import Definitions.hex_2c.hex_e3.Def_HighDimProb_RandomVectors_IsStandardGaussianVector

open MeasureTheory ProbabilityTheory Matrix

namespace NormalCCAux

lemma map_sum_gaussian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {s : ℕ} (ζt : Fin s → Ω → ℝ)
    (hζt : HighDimProb.RandomVectors.IsStandardGaussianVector P ζt) (c : Fin s → ℝ)
    (T : Finset (Fin s)) :
    P.map (∑ j ∈ T, fun ω => c j * ζt j ω) =
      gaussianReal 0 (∑ j ∈ T, (c j ^ 2).toNNReal) := by
  obtain ⟨hm, hind, hlaw⟩ := hζt
  have hind' : iIndepFun (fun j ω => c j * ζt j ω) P :=
    hind.comp (fun j t => c j * t) (fun j => measurable_const.mul measurable_id)
  have hmeas : ∀ j, Measurable (fun ω => c j * ζt j ω) := fun j => measurable_const.mul (hm j)
  have hone : ∀ j, P.map (fun ω => c j * ζt j ω) =
      gaussianReal 0 (c j ^ 2).toNNReal := by
    intro j
    have : (fun ω => c j * ζt j ω) = (fun t => c j * t) ∘ ζt j := rfl
    rw [this, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ => c j * t) (hm j), hlaw j,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [sq_nonneg]
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, gaussianReal_zero_var]
    have : (0 : Ω → ℝ) = fun _ => (0 : ℝ) := rfl
    rw [this, Measure.map_const]
    simp
  | insert a T ha ih =>
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (hind'.indepFun_finsetSum_of_notMem hmeas ha) ih (hone a)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm, add_comm ((c a ^ 2).toNNReal)]
    simpa using h

end NormalCCAux

namespace NormalCCAux

lemma lin_identity {n s : ℕ} (D : Matrix (Fin n) (Fin s) ℝ) (d : Fin s → ℝ) (μ : Fin n → ℝ)
    (μn1 : ℝ) (x : Fin n → ℝ) (z : Fin s → ℝ) :
    (D *ᵥ z + μ) ⬝ᵥ x - (d ⬝ᵥ z + μn1) = z ⬝ᵥ (Dᵀ *ᵥ x - d) + μ ⬝ᵥ x - μn1 := by
  rw [add_dotProduct, dotProduct_sub, dotProduct_comm (D *ᵥ z), dotProduct_mulVec,
    mulVec_transpose, dotProduct_comm z (x ᵥ* D), dotProduct_comm z d]
  ring

lemma norm_identity {n s : ℕ} (D : Matrix (Fin n) (Fin s) ℝ) (d : Fin s → ℝ) (x : Fin n → ℝ) :
    ∑ j, (Dᵀ *ᵥ x - d) j ^ 2 = x ⬝ᵥ ((D * Dᵀ) *ᵥ x) - 2 * ((D *ᵥ d) ⬝ᵥ x) + ∑ j, d j ^ 2 := by
  have h1 : ∀ v : Fin s → ℝ, ∑ j, v j ^ 2 = v ⬝ᵥ v := fun v => by
    simp [dotProduct, sq]
  rw [h1, h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← mulVec_mulVec,
    dotProduct_mulVec x D, ← mulVec_transpose, dotProduct_comm d (Dᵀ *ᵥ x),
    mulVec_transpose, dotProduct_comm (D *ᵥ d) x, dotProduct_mulVec x D d]
  ring

end NormalCCAux

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n s : ℕ}
    (η : Ω → Fin n → ℝ) (ξ : Ω → ℝ) (ζt : Fin s → Ω → ℝ)
    (hζt : HighDimProb.RandomVectors.IsStandardGaussianVector P ζt)
    (D : Matrix (Fin n) (Fin s) ℝ) (d : Fin s → ℝ) (μ : Fin n → ℝ) (μn1 : ℝ)
    (hη : ∀ᵐ ω ∂P, η ω = D *ᵥ (fun j => ζt j ω) + μ)
    (hξ : ∀ᵐ ω ∂P, ξ ω = d ⬝ᵥ (fun j => ζt j ω) + μn1)
    (x : Fin n → ℝ) :
    (∀ᵐ ω ∂P, η ω ⬝ᵥ x - ξ ω = (fun j => ζt j ω) ⬝ᵥ (Dᵀ *ᵥ x - d) + μ ⬝ᵥ x - μn1) ∧
    P.map (fun ω => η ω ⬝ᵥ x - ξ ω) =
      gaussianReal (μ ⬝ᵥ x - μn1) (∑ j, (Dᵀ *ᵥ x - d) j ^ 2).toNNReal ∧
    Integrable (fun ω => η ω ⬝ᵥ x - ξ ω) P ∧
    ∫ ω, (η ω ⬝ᵥ x - ξ ω) ∂P = μ ⬝ᵥ x - μn1 ∧
    variance (fun ω => η ω ⬝ᵥ x - ξ ω) P = ∑ j, (Dᵀ *ᵥ x - d) j ^ 2 ∧
    ∑ j, (Dᵀ *ᵥ x - d) j ^ 2 = x ⬝ᵥ ((D * Dᵀ) *ᵥ x) - 2 * ((D *ᵥ d) ⬝ᵥ x) + ∑ j, d j ^ 2 := by
  set c := Dᵀ *ᵥ x - d with hc
  set m := μ ⬝ᵥ x - μn1 with hm
  have hae : ∀ᵐ ω ∂P, η ω ⬝ᵥ x - ξ ω = (fun j => ζt j ω) ⬝ᵥ c + μ ⬝ᵥ x - μn1 := by
    filter_upwards [hη, hξ] with ω h1 h2
    rw [h1, h2]
    exact NormalCCAux.lin_identity D d μ μn1 x _
  have hS : (fun ω => (fun j => ζt j ω) ⬝ᵥ c + μ ⬝ᵥ x - μn1) =
      (fun t => t + m) ∘ (∑ j, fun ω => c j * ζt j ω) := by
    funext ω
    simp only [Function.comp, Finset.sum_apply, dotProduct, hm]
    rw [add_sub_assoc]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hSm : Measurable (∑ j, fun ω => c j * ζt j ω) := by
    have := hζt.1
    fun_prop
  have hZm : Measurable fun ω => (fun j => ζt j ω) ⬝ᵥ c + μ ⬝ᵥ x - μn1 := by
    rw [hS]; exact (measurable_id.add_const m).comp hSm
  have hζae : AEMeasurable (fun ω => η ω ⬝ᵥ x - ξ ω) P :=
    hZm.aemeasurable.congr (hae.mono fun ω h => h.symm)
  have hmap : P.map (fun ω => η ω ⬝ᵥ x - ξ ω) = gaussianReal m (∑ j, c j ^ 2).toNNReal := by
    rw [Measure.map_congr hae, hS, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ => t + m) hSm,
      NormalCCAux.map_sum_gaussian P ζt hζt c Finset.univ, gaussianReal_map_add_const, zero_add,
      Real.toNNReal_sum_of_nonneg fun j _ => sq_nonneg _]
  have hint : Integrable (fun ω => η ω ⬝ᵥ x - ξ ω) P := by
    have : Integrable id (P.map fun ω => η ω ⬝ᵥ x - ξ ω) := by
      rw [hmap]; exact IsGaussian.integrable_id
    exact (integrable_map_measure aestronglyMeasurable_id hζae).1 this
  refine ⟨hae, hmap, hint, ?_, ?_, NormalCCAux.norm_identity D d x⟩
  · have := integral_map (f := id) hζae aestronglyMeasurable_id
    rw [hmap] at this
    simp only [id_eq] at this
    rw [integral_id_gaussianReal] at this
    exact this.symm
  · have := variance_map (X := id) aemeasurable_id hζae
    rw [hmap, variance_id_gaussianReal] at this
    rw [← Function.id_comp (fun ω => η ω ⬝ᵥ x - ξ ω), ← this]
    exact Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => sq_nonneg _)
