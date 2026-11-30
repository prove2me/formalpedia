-- Prove2me | solution 1 for DirichletTransform.exists_polynomial_carlsonAssociated_exponent_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:59:18.173338+00:00
-- url     : https://prove2.me/submissions/4e8de71d-1c24-48e7-ab9a-0725b5fb15cf

module
public import Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence
public import Definitions.hex_b9.hex_b3.Def_Carlson_Associated_Shift
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_f9.hex_0f.Def_Carlson_R_Associated_ExponentReduction
public import Theorems.hex_6d.hex_ef.Thm_DirichletTransform_carlsonAssociatedRecurrencePolynomial_lower_ne_zero
public import Theorems.hex_8c.hex_a4.Thm_DirichletTransform_carlsonAssociatedRecurrencePolynomial_raise_ne_zero
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_11.hex_f0.Thm_DirichletTransform_denominatorClosure_cancel
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_23.hex_8e.Thm_DirichletTransform_mem_denominatorClosure
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_75.hex_55.Thm_DirichletTransform_sum_carlsonAssociatedRecurrencePolynomial_mul_rIntegral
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



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (t : ℂ) (b : ι → ℂ) (n : ℤ)
    (hb : b ∈ mvBetaConvergent)
    (ht : IsCarlsonGammaRegular (1 - t))
    (hct : IsCarlsonGammaRegular ((∑ i, b i) + t - Fintype.card ι + 2)) :
    ∃ d : MvPolynomial ι ℂ, d ≠ 0 ∧
      ∃ p : Fin (Fintype.card ι) → MvPolynomial ι ℂ,
        ∀ z ∈ carlsonRVariableDomain,
          d.eval z * carlsonRIntegral (t + n) b z =
            ∑ j, (p j).eval z * carlsonRIntegral (t - (j : ℕ)) b z := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let _ := hι
    refine ⟨1, one_ne_zero, 0, ?_⟩
    simp [carlsonRIntegral]
  | inr hι =>
    let _ := hι
    let D := {z : ι → ℂ // z ∈ carlsonRVariableDomain}
    let A := MvPolynomial ι ℂ
    let : Module A (D → ℂ) := Module.compHom _
      (RingHom.pi (fun z : D => MvPolynomial.eval z.1))
    let F : ℂ → D → ℂ := fun u z => carlsonRIntegral u b z.1
    let P : Submodule A (D → ℂ) :=
      Submodule.span A (Set.range (fun j : Fin (Fintype.card ι) => F (t - (j : ℕ))))
    let Q := denominatorClosure P
    have hbase (j : ℕ) (hj : j < Fintype.card ι) : F (t - j) ∈ Q :=
      mem_denominatorClosure P (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    have hstep (a : ℂ) (i : ℕ) (hi : i ≤ Fintype.card ι)
        (hci : carlsonAssociatedRecurrencePolynomial i a ((∑ j, b j) - a) b ≠ 0)
        (hrest : ∀ j ∈ Finset.range (Fintype.card ι + 1), j ≠ i → F (-a - j) ∈ Q) :
        F (-a - i) ∈ Q := by
      let C := fun j => carlsonAssociatedRecurrencePolynomial j a ((∑ l, b l) - a) b
      have hsum : ∑ j ∈ Finset.range (Fintype.card ι + 1), C j • F (-a - j) = 0 := by
        ext z
        simp only [Finset.sum_apply, Pi.zero_apply]
        exact sum_carlsonAssociatedRecurrencePolynomial_mul_rIntegral a hb z.2
      have hmem : ∑ j ∈ (Finset.range (Fintype.card ι + 1)).erase i,
          C j • F (-a - j) ∈ Q := by
        apply Q.sum_mem
        intro j hj
        exact Q.smul_mem _ (hrest j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      have heq := Finset.sum_erase_add (Finset.range (Fintype.card ι + 1))
        (fun j => C j • F (-a - j)) (Finset.mem_range.mpr (by omega : i < Fintype.card ι + 1))
      rw [hsum] at heq
      apply denominatorClosure_cancel P hci
      exact (eq_neg_of_add_eq_zero_right heq) ▸ Q.neg_mem hmem
    have hdown (m : ℕ) : F (t - m) ∈ Q := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm : m < Fintype.card ι
        · exact hbase m hm
        have he : t - (m : ℂ) = -(-t + (m - Fintype.card ι : ℕ)) - Fintype.card ι := by
          rw [Nat.cast_sub (by omega : Fintype.card ι ≤ m)]
          ring
        rw [he]
        apply hstep _ _ le_rfl
        · have hc := carlsonAssociatedRecurrencePolynomial_lower_ne_zero ht b
            (fun _ => 1) (by intro i; norm_num [carlsonRVariableDomain, carlsonRightHalfPlane])
            (m - Fintype.card ι)
          intro h
          apply hc
          rw [show (∑ i, b i) + t - (m - Fintype.card ι : ℕ) =
            (∑ i, b i) - (-t + (m - Fintype.card ι : ℕ)) by ring, h, map_zero]
        · intro j hj hji
          have hj' := Finset.mem_range.mp hj
          have heq : -(-t + (m - Fintype.card ι : ℕ)) - j =
              t - (m - Fintype.card ι + j : ℕ) := by push_cast; ring
          rw [heq]
          exact ih _ (by omega)
    have hup (m : ℕ) : F (t + m) ∈ Q := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        cases m with
        | zero => simpa using hdown 0
        | succ m =>
          have he : t + (m + 1 : ℕ) = -(-(t + m + 1)) - (0 : ℕ) := by push_cast; ring
          rw [he]
          apply hstep _ _ (Nat.zero_le _)
          · have hc := carlsonAssociatedRecurrencePolynomial_raise_ne_zero b (fun _ => 1) hct m
            intro h
            apply hc
            rw [show (∑ i, b i) + t + m + 1 = (∑ i, b i) - (-(t + m + 1)) by ring,
              h, map_zero]
          · intro j hj hj0
            by_cases hjm : j ≤ m + 1
            · have heq : -(-(t + m + 1)) - j = t + (m + 1 - j : ℕ) := by
                rw [Nat.cast_sub hjm]; push_cast; ring
              rw [heq]
              exact ih _ (by omega)
            · have heq : -(-(t + m + 1)) - j = t - (j - (m + 1) : ℕ) := by
                rw [Nat.cast_sub (by omega : m + 1 ≤ j)]; push_cast; ring
              rw [heq]
              exact hdown _
    have hn : F (t + n) ∈ Q := by
      cases n with
      | ofNat m => exact hup m
      | negSucc m => simpa [Int.cast_negSucc, sub_eq_add_neg] using hdown (m + 1)
    obtain ⟨d, hd, hspan⟩ := hn
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hspan
    refine ⟨d, hd, p, ?_⟩
    intro z hz
    have heq := congrFun hp (⟨z, hz⟩ : D)
    simp only [Finset.sum_apply] at heq
    change (∑ j, (p j).eval z * carlsonRIntegral (t - (j : ℕ)) b z) =
      d.eval z * carlsonRIntegral (t + n) b z at heq
    exact heq.symm
end DirichletTransform
