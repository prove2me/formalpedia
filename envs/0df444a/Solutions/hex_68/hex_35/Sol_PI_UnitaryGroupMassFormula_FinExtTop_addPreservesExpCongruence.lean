-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.FinExtTop.addPreservesExpCongruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:21.345974+00:00
-- url     : https://prove2.me/submissions/3c6f6d8f-1f77-4745-9e4a-ba5db2d9af34

import Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Theorems.hex_7f.hex_37.Thm_PI_UnitaryGroupMassFormula_FinExtTop_mem_fracB
import Theorems.hex_99.hex_b6.Thm_PI_UnitaryGroupMassFormula_FinExtTop_algebraMap_mem_fracB
import Theorems.hex_d4.hex_f2.Thm_PI_UnitaryGroupMassFormula_FinExtTop_fracB_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FinExtTop
open PI.FinExtTop Topology Filter
namespace PI.UnitaryGroupMassFormula.FinExtTop
theorem _root_.solution : S3 := by
  unfold S3
  intro O' _ _ _ _ hadic
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  letI : TopologicalSpace (FractionRing O') := (fracB_basis hϖ).topology
  have hring : IsTopologicalRing (FractionRing O') := by
    first
    | exact (fracB_basis hϖ).toRingFilterBasis.isTopologicalRing
    | exact @RingFilterBasis.isTopologicalRing _ _ (fracB_basis hϖ).toRingFilterBasis
    | infer_instance
  have hadd : IsTopologicalAddGroup (FractionRing O') := by
    first
    | exact hring.toIsTopologicalAddGroup
    | exact @IsTopologicalRing.toIsTopologicalAddGroup _ _ _ hring
    | infer_instance
  have hnhds : (nhds (0 : FractionRing O')).HasBasis (fun _ : ℕ => True)
      (fun i => (fracB ϖ i : Set (FractionRing O'))) := by
    first
    | exact (fracB_basis hϖ).toRing_subgroups_basis.hasBasis_nhds_zero
    | exact (fracB_basis hϖ).toRingSubgroupsBasis.hasBasis_nhds_zero
    | exact (fracB_basis hϖ).toRing_subgroups_basis.hasBasis_nhds_zero'
  have hringO : IsTopologicalRing O' := by
    have h' : ‹TopologicalSpace O'› = (IsLocalRing.maximalIdeal O').adicTopology := hadic
    rw [h']
    first
    | exact (IsLocalRing.maximalIdeal O').adic_basis.toRingFilterBasis.isTopologicalRing
    | infer_instance
  have hm : IsLocalRing.maximalIdeal O' = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hpow : ∀ i : ℕ, ((IsLocalRing.maximalIdeal O' ^ i : Ideal O') : Set O') = {x | ϖ ^ i ∣ x} := by
    intro i
    ext x
    simp only [hm, Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton,
      Set.mem_setOf_eq]
  have hadic' := isAdic_iff.1 hadic
  have hnhdsO : (nhds (0 : O')).HasBasis (fun _ : ℕ => True) (fun i => {x : O' | ϖ ^ i ∣ x}) := by
    refine ⟨fun s => ⟨fun hs => ?_, fun ⟨i, _, hi⟩ => ?_⟩⟩
    · obtain ⟨i, hi⟩ := hadic'.2 s hs
      exact ⟨i, trivial, by rw [← hpow]; exact hi⟩
    · refine Filter.mem_of_superset ((hadic'.1 i).mem_nhds ?_) (by rw [hpow]; exact hi)
      exact zero_mem _
  have hpre : ∀ i : ℕ, algebraMap O' (FractionRing O') ⁻¹' (fracB ϖ i : Set (FractionRing O')) =
      {x : O' | ϖ ^ i ∣ x} := by
    intro i
    ext x
    exact algebraMap_mem_fracB
  haveI := hring
  haveI := hringO
  have h0 : nhds (0 : O') = Filter.comap (algebraMap O' (FractionRing O')) (nhds 0) := by
    refine hnhdsO.eq_of_same_basis ?_
    have h2 := hnhds.comap (algebraMap O' (FractionRing O'))
    simp only [hpre] at h2
    exact h2
  have hind : Topology.IsInducing (algebraMap O' (FractionRing O')) := by
    refine Topology.isInducing_iff_nhds.2 fun x => ?_
    rw [← nhds_translation_add_neg x, ← nhds_translation_add_neg (algebraMap O' (FractionRing O') x),
      h0, Filter.comap_comap, Filter.comap_comap]
    congr 1
    funext y
    simp only [Function.comp, map_add, map_neg]
  have hcont : Continuous (algebraMap O' (FractionRing O')) := hind.continuous
  have hrange : Set.range (algebraMap O' (FractionRing O')) = (fracB ϖ 0 : Set (FractionRing O')) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, mem_fracB, pow_zero, mul_one]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hopen : IsOpen (fracB ϖ 0 : Set (FractionRing O')) :=
    (fracB ϖ 0).toAddSubgroup.isOpen_of_mem_nhds (hnhds.mem_of_mem trivial)
  refine ⟨inferInstance, hadd, continuousSMul_of_algebraMap O' (FractionRing O') hcont, ?_⟩
  first
  | exact ⟨⟨hind, IsFractionRing.injective O' (FractionRing O')⟩, by rw [hrange]; exact hopen⟩
  | (show Topology.IsOpenEmbedding _
     exact ⟨⟨hind, IsFractionRing.injective O' (FractionRing O')⟩, by rw [hrange]; exact hopen⟩)
end PI.UnitaryGroupMassFormula.FinExtTop
