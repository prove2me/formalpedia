-- Prove2me | solution 1 for ProbabilityTheory.integral_dirichletMeasure_comp_stdSimplexAggregate_monomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:54:04.616816+00:00
-- url     : https://prove2.me/submissions/e9d0a32a-1f4b-4f42-a303-b61b3025d259

module
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Theorems.hex_6b.hex_a0.Thm_ProbabilityTheory_mem_mvRealBetaDomain_stdSimplexAggregate
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict
public import Theorems.hex_6b.hex_b7.Thm_ProbabilityTheory_integrable_of_continuous_of_restrict_stdSimplex
public import Theorems.hex_5d.hex_e8.Thm_ProbabilityTheory_integral_dirichletMeasure_monomial
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure
public import Theorems.hex_3a.hex_e7.Thm_Real_gamma_add_nat_div_gamma_eq_ascPochhammer
public import Theorems.hex_91.hex_19.Thm_ascPochhammer_eval_sum
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution
    [Nonempty ι] {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (m : κ → ℕ) :
    ∫ u, (∏ k, stdSimplexAggregate f u k ^ m k) ∂(dirichletMeasure b) =
      ∫ v, (∏ k, v k ^ m k) ∂(dirichletMeasure (stdSimplexAggregate f b)) := by
  classical
  have : Nonempty κ := ⟨f (Classical.arbitrary ι)⟩
  let fiber (k : κ) : Finset ι := Finset.univ.filter (fun i => f i = k)
  have hAgg (u : ι → ℝ) (k : κ) :
      stdSimplexAggregate f u k = ∑ i ∈ fiber k, u i := by
    simp [fiber, stdSimplexAggregate, FunOnFinite.linearMap_apply_apply]
  have hb' : stdSimplexAggregate f b ∈ mvRealBetaDomain :=
    mem_mvRealBetaDomain_stdSimplexAggregate hf hb
  have hsum_b : ∑ i, b i = ∑ k, stdSimplexAggregate f b k := by
    simp_rw [hAgg]
    exact (Finset.sum_fiberwise (Finset.univ : Finset ι) f b).symm
  have hexpand (u : ι → ℝ) :
      ∏ k, stdSimplexAggregate f u k ^ m k =
        ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
          (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
            ∏ i, u i ^ p (f i) i := by
    simp_rw [hAgg]
    have hbinoms (k : κ) :
        (∑ i ∈ fiber k, u i) ^ m k =
          ∑ α ∈ Finset.piAntidiag (fiber k) (m k),
            (Nat.multinomial (fiber k) α : ℝ) * ∏ i ∈ fiber k, u i ^ α i :=
      Finset.sum_pow_eq_sum_piAntidiag (fiber k) (fun i => u i) (m k)
    simp_rw [hbinoms]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hcoord :
        ∏ k, ∏ i ∈ fiber k, u i ^ p k i =
          ∏ k, ∏ i ∈ fiber k, u i ^ p (f i) i := by
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
      have hik : f i = k := (Finset.mem_filter.mp hi).2
      simp [hik]
    rw [hcoord, Finset.prod_fiberwise (Finset.univ : Finset ι) f]
  have hdeg (p : κ → (ι → ℕ))
      (hp : p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k))) :
      ∑ i, p (f i) i = ∑ k, m k := by
    have hp' : ∀ k, p k ∈ Finset.piAntidiag (fiber k) (m k) := by
      simpa [Fintype.mem_piFinset] using hp
    calc
      ∑ i, p (f i) i
          = ∑ k, ∑ i ∈ fiber k, p (f i) i :=
            (Finset.sum_fiberwise (Finset.univ : Finset ι) f
              (fun i => p (f i) i)).symm
      _ = ∑ k, ∑ i ∈ fiber k, p k i := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
            have hik : f i = k := (Finset.mem_filter.mp hi).2
            simp [hik]
      _ = ∑ k, m k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact (Finset.mem_piAntidiag.mp (hp' k)).1
  have hsum_pos : 0 < ∑ i, b i :=
    Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hDpos :
      0 < (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i) := by
    rw [← gamma_add_nat_div_gamma_eq_ascPochhammer _ hsum_pos]
    positivity
  have hDne : (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i) ≠ 0 := ne_of_gt hDpos
  have hN (p : κ → (ι → ℕ)) :
      ∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i) =
        ∏ k, ∏ i ∈ fiber k, (ascPochhammer ℝ (p k i)).eval (b i) := by
    have hcoord :
        ∏ k, ∏ i ∈ fiber k, (ascPochhammer ℝ (p (f i) i)).eval (b i) =
          ∏ k, ∏ i ∈ fiber k, (ascPochhammer ℝ (p k i)).eval (b i) := by
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
      have hik : f i = k := (Finset.mem_filter.mp hi).2
      simp [hik]
    rw [← hcoord, Finset.prod_fiberwise (Finset.univ : Finset ι) f]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand)]
  have hterm (p : κ → (ι → ℕ)) :
      Integrable (fun u : ι → ℝ =>
        (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
          ∏ i, u i ^ p (f i) i) (dirichletMeasure b) := by
    let : IsProbabilityMeasure (dirichletMeasure b) :=
      isProbabilityMeasure_dirichletMeasure hb
    exact (integrable_of_continuous_of_restrict_stdSimplex
      (dirichletMeasure_restrict b) (by fun_prop)).const_mul _
  rw [integral_finsetSum _ fun p _ => hterm p]
  simp_rw [integral_const_mul]
  have hsum :
      ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
          (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
            ∫ u, (∏ i, u i ^ p (f i) i) ∂(dirichletMeasure b) =
        (∏ k, (ascPochhammer ℝ (m k)).eval (stdSimplexAggregate f b k)) /
          (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i) := by
    have hinter (p : κ → ι → ℕ)
        (hp : p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k))) :
        ∫ u, (∏ i, u i ^ p (f i) i) ∂(dirichletMeasure b) =
          (∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i)) /
            (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i) := by
      rw [integral_dirichletMeasure_monomial hb (fun i => p (f i) i), hdeg p hp]
    have h1 :
        ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
            (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
              ∫ u, (∏ i, u i ^ p (f i) i) ∂(dirichletMeasure b) =
          ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
            (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
              ((∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i)) /
                (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i)) :=
      Finset.sum_congr rfl fun p hp => by rw [hinter p hp]
    rw [h1]
    have hvander :
        ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
            (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
              ∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i) =
          ∏ k, (ascPochhammer ℝ (m k)).eval (stdSimplexAggregate f b k) := by
      have hprod (p : κ → ι → ℕ) :
          (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
              ∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i) =
            ∏ k, ((Nat.multinomial (fiber k) (p k) : ℝ) *
              ∏ i ∈ fiber k, (ascPochhammer ℝ (p k i)).eval (b i)) := by
        rw [hN p, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun p _ => hprod p]
      rw [← Finset.prod_univ_sum
        (t := fun k => Finset.piAntidiag (fiber k) (m k))
        (f := fun k α =>
          (Nat.multinomial (fiber k) α : ℝ) *
            ∏ i ∈ fiber k, (ascPochhammer ℝ (α i)).eval (b i))]
      refine Finset.prod_congr rfl fun k _ => ?_
      simpa [hAgg] using
        (ascPochhammer_eval_sum (fiber k) b (m k)).symm
    have h2 :
        ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
            (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
              ((∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i)) /
                (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i)) =
          (∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
              (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
                ∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i)) /
            (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i) := by
      have h2a :
          ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
              (∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
                ((∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i)) /
                  (ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i)) =
            ∑ p ∈ Fintype.piFinset (fun k => Finset.piAntidiag (fiber k) (m k)),
              ((∏ k, (Nat.multinomial (fiber k) (p k) : ℝ)) *
                ∏ i, (ascPochhammer ℝ (p (f i) i)).eval (b i)) *
                ((ascPochhammer ℝ (∑ k, m k)).eval (∑ i, b i))⁻¹ :=
        Finset.sum_congr rfl fun p _ => by rw [div_eq_mul_inv, mul_assoc]
      rw [h2a, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [h2, hvander]
  rw [hsum, integral_dirichletMeasure_monomial hb' m, hsum_b]
end ProbabilityTheory
