-- Prove2me | solution 1 for DirichletTransform.exists_polynomial_relation_associatedR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:19:01.405394+00:00
-- url     : https://prove2.me/submissions/ec3a9c62-b6aa-46ad-91fb-3523de35ef18

module
public import Definitions.hex_f9.hex_0f.Def_Carlson_R_Associated_ExponentReduction
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Definitions.hex_23.hex_6d.Def_Carlson_R_AssociatedDependence
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_58.hex_a5.Thm_Complex_sum_re_pos_of_mem_mvBetaConvergent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_11.hex_f0.Thm_DirichletTransform_denominatorClosure_cancel
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_8e.hex_89.Thm_DirichletTransform_exists_polynomial_carlsonAssociated_exponent_reduction
public import Theorems.hex_90.hex_71.Thm_DirichletTransform_exists_relation_of_mem_denominatorClosure
public import Theorems.hex_15.hex_9a.Thm_DirichletTransform_regCarlsonRIntegral_eq_update_add_one
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


section
set_option autoImplicit true
attribute [local instance] DirichletTransform._p2m_local_instance_5297bd957d_37
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem polynomial_smul_apply (p : MvPolynomial ι ℂ)
    (f : CarlsonVariableFunctions ι) (z : {z : ι → ℂ // z ∈ carlsonRVariableDomain}) :
    (p • f) z = p.eval z.1 * f z := rfl
private theorem sum_mul_carlsonRIntegral_eq_update_add_one
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    (∑ j, b j) * carlsonRIntegral t b z =
      ((∑ j, b j) + t) * carlsonRIntegral t (addDirichletUnit b i) z -
        t * z i * carlsonRIntegral (t - 1) (addDirichletUnit b i) z := by
  let : Nonempty ι := ⟨i⟩
  have hc := ne_zero_of_re_pos (sum_re_pos_of_mem_mvBetaConvergent hb)
  simp only [carlsonRIntegral, sum_addDirichletUnit, Gamma_add_one _ hc]
  rw [regCarlsonRIntegral_eq_update_add_one t hb hz i]
  ring
private theorem carlsonRIntegral_mem_of_nat_shift
    (P : Submodule (MvPolynomial ι ℂ) (CarlsonVariableFunctions ι))
    (n : ι → ℕ) (b : ι → ℂ) (hb : b ∈ mvBetaConvergent) (t : ℂ)
    (hupper : ∀ m : ℤ, (fun z => carlsonRIntegral (t + m)
      (fun i => b i + n i) z.1) ∈ denominatorClosure P) :
    (fun z => carlsonRIntegral t b z.1) ∈ denominatorClosure P := by
  induction n using (measure (fun n : ι → ℕ => ∑ i, n i)).wf.induction generalizing b t with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using hupper 0
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      simpa only [funext_iff, Pi.zero_apply, not_forall] using hn
    let n' := Function.update n i (n i - 1)
    have hlt : (∑ j, n' j) < ∑ j, n j := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hji : j = i <;> simp [n', hji]
      · exact ⟨i, Finset.mem_univ _, by simp [n']; omega⟩
    have hB : (fun j => addDirichletUnit b i j + (n' j : ℂ)) =
        (fun j => b j + (n j : ℂ)) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp only [addDirichletUnit, n', Function.update_self]
        rw [Nat.cast_sub (by omega : 1 ≤ n i)]
        push_cast
        ring
      · simp [addDirichletUnit, n', hji]
    have hb' := addDirichletUnit_mem_mvBetaConvergent hb i
    have h₀ := ih n' hlt (addDirichletUnit b i) hb' t
      (fun m => by simpa only [hB] using hupper m)
    have h₁ := ih n' hlt (addDirichletUnit b i) hb' (t - 1) (fun m => by
      rw [hB, show t - 1 + (m : ℂ) = t + (m - 1 : ℤ) by push_cast; ring]
      exact hupper (m - 1))
    let : Nonempty ι := ⟨i⟩
    have hc := ne_zero_of_re_pos (sum_re_pos_of_mem_mvBetaConvergent hb)
    apply denominatorClosure_cancel P (c := MvPolynomial.C (∑ j, b j))
      (by simpa only [ne_eq, MvPolynomial.C_eq_zero] using hc)
    have heq : MvPolynomial.C (σ := ι) (∑ j, b j) •
        (fun z : {z : ι → ℂ // z ∈ carlsonRVariableDomain} => carlsonRIntegral t b z.1) =
        MvPolynomial.C (σ := ι) ((∑ j, b j) + t) •
          (fun z : {z : ι → ℂ // z ∈ carlsonRVariableDomain} =>
            carlsonRIntegral t (addDirichletUnit b i) z.1) -
        (MvPolynomial.C t * MvPolynomial.X i) •
          (fun z : {z : ι → ℂ // z ∈ carlsonRVariableDomain} =>
            carlsonRIntegral (t - 1) (addDirichletUnit b i) z.1) := by
      ext z
      simp only [Pi.sub_apply, polynomial_smul_apply, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact sum_mul_carlsonRIntegral_eq_update_add_one t hb z.2 i
    rw [heq]
    exact (denominatorClosure P).sub_mem
      ((denominatorClosure P).smul_mem _ h₀) ((denominatorClosure P).smul_mem _ h₁)
private theorem isCarlsonGammaRegular_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    IsCarlsonGammaRegular w := by
  intro n hn
  have he := congrArg Complex.re hn
  simp only [neg_re, natCast_re] at he
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith
private theorem exists_common_carlsonAssociated_parameters [Nonempty ι]
    (t : ℂ) (b : ι → ℂ)
    (s : Fin (Fintype.card ι + 1) → CarlsonRAssociatedShift ι) :
    ∃ N : ℕ, ∃ B : ι → ℂ, B ∈ mvBetaConvergent ∧
      IsCarlsonGammaRegular (1 - (t - N)) ∧
      IsCarlsonGammaRegular ((∑ i, B i) + (t - N) - Fintype.card ι + 2) ∧
      ∀ j, ∃ n : ι → ℕ, B = fun i => (s j).parameterValue b i + n i := by
  obtain ⟨N, hN⟩ := exists_nat_gt t.re
  obtain ⟨L, hL⟩ := exists_nat_gt ((N : ℝ) + Fintype.card ι - t.re)
  choose n hn using fun i => exists_nat_gt (-(b i).re)
  let k : ι → ℕ := fun i => Finset.univ.sup (fun j => ((s j).parameter i).toNat) + n i
  have hk (j) (i) : (s j).parameter i ≤ (k i : ℤ) := by
    have h := Finset.le_sup (f := fun j => ((s j).parameter i).toNat) (Finset.mem_univ j)
    dsimp [k]
    omega
  let c : ι → ℂ := fun i => b i + k i
  have hc : c ∈ mvBetaConvergent := by
    intro i
    have hi := hn i
    have hki : (n i : ℝ) ≤ (k i : ℝ) := by
      exact_mod_cast (Nat.le_add_left (n i) (Finset.univ.sup (fun j => ((s j).parameter i).toNat)))
    change 0 < (b i + (k i : ℂ)).re
    simp only [add_re, natCast_re]
    linarith
  let B : ι → ℂ := fun i => c i + L
  have hB : B ∈ mvBetaConvergent := by
    intro i
    change 0 < (c i + (L : ℂ)).re
    simp only [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg (hc i) (Nat.cast_nonneg L)
  refine ⟨N, B, hB, isCarlsonGammaRegular_of_re_pos ?_,
    isCarlsonGammaRegular_of_re_pos ?_, ?_⟩
  · simp only [sub_re, one_re, natCast_re]
    linarith
  · have hcpos := sum_re_pos_of_mem_mvBetaConvergent hc
    have hkpos : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hsum : (∑ i, B i).re = (∑ i, c i).re + Fintype.card ι * L := by
      simp [B, Finset.sum_add_distrib]
    simp only [add_re, sub_re, natCast_re, re_ofNat, hsum]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · intro j
    refine ⟨fun i => ((k i : ℤ) + L - (s j).parameter i).toNat, ?_⟩
    ext i
    have hnonneg : 0 ≤ (k i : ℤ) + L - (s j).parameter i := by
      have := hk j i
      omega
    have he : (((((k i : ℤ) + L - (s j).parameter i).toNat : ℕ) : ℤ) : ℂ) =
        ((k i : ℤ) + L - (s j).parameter i : ℤ) :=
      congrArg (Int.cast : ℤ → ℂ) (Int.toNat_of_nonneg hnonneg)
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add] at he
    dsimp [B, c, CarlsonRAssociatedShift.parameterValue]
    rw [he]
    ring
end DirichletTransform
end CarlsonR
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
attribute [local instance] DirichletTransform._p2m_local_instance_5297bd957d_37
namespace DirichletTransform
theorem _root_.solution
    (t : ℂ) (b : ι → ℂ)
    (s : Fin (Fintype.card ι + 1) → CarlsonRAssociatedShift ι)
    (hconv : ∀ j, (s j).parameterValue b ∈ mvBetaConvergent) :
    ∃ A : Fin (Fintype.card ι + 1) → MvPolynomial ι ℂ,
      (∃ j, A j ≠ 0) ∧
      ∀ z ∈ carlsonRVariableDomain,
        ∑ j, (A j).eval z *
          carlsonRIntegral ((s j).exponentValue t) ((s j).parameterValue b) z = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let _ := hι
    refine ⟨fun _ => 1, ⟨0, one_ne_zero⟩, ?_⟩
    simp [carlsonRIntegral]
  | inr hι =>
    let _ := hι
    obtain ⟨N, B, hB, hT, hBT, hshift⟩ :=
      exists_common_carlsonAssociated_parameters t b s
    let v : Fin (Fintype.card ι) → CarlsonVariableFunctions ι :=
      fun j z => carlsonRIntegral ((t - N) - (j : ℕ)) B z.1
    let P := Submodule.span (MvPolynomial ι ℂ) (Set.range v)
    have hfixed (m : ℤ) : (fun z => carlsonRIntegral ((t - N) + m) B z.1) ∈
        denominatorClosure P := by
      obtain ⟨d, hd, p, hp⟩ :=
        exists_polynomial_carlsonAssociated_exponent_reduction (t - N) B m hB hT hBT
      refine ⟨d, hd, ?_⟩
      have heq : d • (fun z => carlsonRIntegral ((t - N) + m) B z.1) =
          ∑ j, p j • v j := by
        ext z
        simp only [Finset.sum_apply]
        exact hp z.1 z.2
      rw [heq]
      exact P.sum_mem fun j _ => P.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    let w : Fin (Fintype.card ι + 1) → CarlsonVariableFunctions ι :=
      fun j z => carlsonRIntegral ((s j).exponentValue t) ((s j).parameterValue b) z.1
    have hw (j) : w j ∈ denominatorClosure P := by
      obtain ⟨n, hn⟩ := hshift j
      apply carlsonRIntegral_mem_of_nat_shift P n _ (hconv j)
      intro m
      rw [← hn, show (s j).exponentValue t + (m : ℂ) =
        (t - N) + ((N : ℤ) + (s j).exponent + m : ℤ) by
          dsimp [CarlsonRAssociatedShift.exponentValue]; push_cast; ring]
      exact hfixed _
    obtain ⟨a, ha, hrel⟩ := exists_relation_of_mem_denominatorClosure v w (by simp) hw
    refine ⟨a, ha, ?_⟩
    intro z hz
    have heq := congrFun hrel ⟨z, hz⟩
    simp only [Finset.sum_apply, Pi.zero_apply] at heq
    exact heq
end DirichletTransform
