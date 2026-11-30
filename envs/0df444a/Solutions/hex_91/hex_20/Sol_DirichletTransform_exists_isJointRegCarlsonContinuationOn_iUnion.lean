-- Prove2me | solution 1 for DirichletTransform.exists_isJointRegCarlsonContinuationOn_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:34.026142+00:00
-- url     : https://prove2.me/submissions/d82f8423-a6b5-4c04-b538-b9dc8387d9ae

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Theorems.hex_be.hex_bf.Thm_DirichletTransform_isOpen_carlsonNodeDomain
public import Theorems.hex_05.hex_c3.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_mono
public import Theorems.hex_08.hex_99.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_eqOn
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
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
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
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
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
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (U : ℕ → Set ℂ) (hUo : ∀ n, IsOpen (U n))
    (hUc : ∀ n, IsConnected (U n)) (hUm : Monotone U)
    {f : ℂ → ℂ}
    (hF : ∀ n, ∃ F : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      IsJointRegCarlsonContinuationOn (U n) f F) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      IsJointRegCarlsonContinuationOn (⋃ n, U n) f G := by
  choose F hF using hF
  have hcompat (n m : ℕ) (p : (ι → ℂ) × (ι → ℂ))
      (hn : Set.range p.2 ⊆ U n) (hm : Set.range p.2 ⊆ U m) : F n p = F m p := by
    rcases le_total n m with hnm | hmn
    · exact (hF n).eqOn (hUo n) (hUc n) ((hF m).mono (hUm hnm)) hn
    · exact ((hF m).eqOn (hUo m) (hUc m) ((hF n).mono (hUm hmn)) hm).symm
  let G := fun p : (ι → ℂ) × (ι → ℂ) =>
    if h : ∃ n, Set.range p.2 ⊆ U n then F h.choose p else 0
  have heq (n : ℕ) (p : (ι → ℂ) × (ι → ℂ))
      (hp : Set.range p.2 ⊆ U n) : G p = F n p := by
    have h : ∃ m, Set.range p.2 ⊆ U m := ⟨n, hp⟩
    dsimp only [G]
    rw [dif_pos h]
    exact hcompat h.choose n p h.choose_spec hp
  refine ⟨G, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := (Set.finite_range p.2).isCompact.elim_directed_cover
      U hUo hp hUm.directed_le
    apply ((hF n).1 p hn).congr
    have ho : IsOpen {q : (ι → ℂ) × (ι → ℂ) | Set.range q.2 ⊆ U n} :=
      (isOpen_carlsonNodeDomain (hUo n)).preimage continuous_snd
    filter_upwards [ho.eventually_mem hn] with q hq
    exact (heq n q hq).symm
  · intro z hz b hb
    obtain ⟨n, hn⟩ := ((Set.finite_range z).isCompact_convexHull ℝ).elim_directed_cover
      U hUo hz hUm.directed_le
    dsimp only
    rw [heq n (b, z) ((subset_convexHull ℝ (Set.range z)).trans hn)]
    exact (hF n).2 z hn hb
end DirichletTransform
