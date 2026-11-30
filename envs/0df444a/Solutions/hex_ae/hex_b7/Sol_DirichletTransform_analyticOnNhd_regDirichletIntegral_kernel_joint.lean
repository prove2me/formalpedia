-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regDirichletIntegral_kernel_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:49:47.018568+00:00
-- url     : https://prove2.me/submissions/2c1677fc-53d4-4dbd-9e82-cf29947e69fb

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Theorems.hex_30.hex_e0.Thm_DirichletTransform_continuousOn_complexSimplexKernel
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_analyticOnNhd_regDirichletIntegral_kernel
public import Theorems.hex_77.hex_c2.Thm_DirichletTransform_locallyBounded_regDirichletIntegral_kernel
public import Theorems.hex_42.hex_c4.Thm_AnalyticOnNhd_analyticAt_update
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn
public import Theorems.hex_21.hex_4e.Thm_SeveralComplexVariables_analyticOnNhd_of_separately_analytic_locally_bounded
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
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
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} (hU : IsOpen U) {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    AnalyticOnNhd ℂ (fun p : (ι → ℂ) × (κ → ℂ) =>
      regDirichletIntegral p.1 (fun u => H (p.2, fun i => (u i : ℂ))))
      (mvBetaConvergent ×ˢ U) := by
  let L := ContinuousLinearEquiv.sumPiEquivProdPi ℂ ι κ (fun _ => ℂ)
  have hLapply (q : (ι ⊕ κ) → ℂ) : L q = ((fun i => q (.inl i)), (fun i => q (.inr i))) := rfl
  let V := L ⁻¹' (mvBetaConvergent ×ˢ U)
  let G := fun q : (ι ⊕ κ) → ℂ => regDirichletIntegral (L q).1
    (fun u => H ((L q).2, fun i => (u i : ℂ)))
  have hV : IsOpen V := (isOpen_mvBetaConvergent.prod hU).preimage L.continuous
  have hc := continuousOn_complexSimplexKernel hH.continuousOn hW
  have hG : AnalyticOnNhd ℂ G V := by
    apply SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded hV
    · intro q hq k
      have hupdateB (v : ι → ℂ) (i : ι) (w : ℂ) :
          Function.update v i w = fun j => if j = i then w else v j := by
        funext j
        simp only [Function.update_apply]
      have hupdateZ (v : κ → ℂ) (i : κ) (w : ℂ) :
          Function.update v i w = fun j => if j = i then w else v j := by
        funext j
        simp only [Function.update_apply]
      cases k with
      | inl i =>
        have hcont : ContinuousOn (fun u => H ((L q).2, fun i => (u i : ℂ)))
            (Convexity.StdSimplex.coordinateSet ℝ ι) :=
          hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hq.2, hu⟩)
        have h := (isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
          (regDirichletIntegral_analyticOn hcont)).analyticAt_update hq.1 i
        change AnalyticAt ℂ (fun w => regDirichletIntegral
          (Function.update (fun j => q (.inl j)) i w)
          (fun u => H ((fun j => q (.inr j)), fun j => (u j : ℂ)))) (q (.inl i)) at h
        dsimp only [G]
        simp only [hLapply]
        simpa only [hupdateB, Function.update_apply, Sum.inl.injEq,
          reduceCtorEq, if_false] using! h
      | inr i =>
        have h := (analyticOnNhd_regDirichletIntegral_kernel hU hH hW hq.1).analyticAt_update hq.2 i
        change AnalyticAt ℂ (fun w => regDirichletIntegral (fun j => q (.inl j))
          (fun u => H (Function.update (fun j => q (.inr j)) i w,
            fun j => (u j : ℂ)))) (q (.inr i)) at h
        dsimp only [G]
        simp only [hLapply]
        simpa only [hupdateZ, Function.update_apply, Sum.inr.injEq,
          reduceCtorEq, if_false] using! h
    · intro q hq
      obtain ⟨M, hM⟩ := locallyBounded_regDirichletIntegral_kernel
        (F := fun z u => H (z, fun i => (u i : ℂ))) hU hc hq.1 hq.2
      exact ⟨M, L.continuous.continuousAt.tendsto.eventually hM⟩
  intro p hp
  have hmem : L.symm p ∈ V := by simpa [V] using hp
  have h := (hG _ hmem).comp_of_eq (L.symm.analyticAt p) rfl
  simpa [G] using! h
end DirichletTransform
