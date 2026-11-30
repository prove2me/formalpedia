-- Prove2me | solution 1 for SeveralComplexVariables.isCompact_closure_of_holomorphic_bounded_on_compacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:41:58.377713+00:00
-- url     : https://prove2.me/submissions/4ca415fd-36ae-4bab-b317-62a136714c6c

module
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Definitions.hex_51.hex_de.Def_SeveralComplexVariables_Montel
public import Theorems.hex_e5.hex_64.Thm_SeveralComplexVariables_equicontinuous_of_holomorphic_bounded_on_compacts
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution
    [FiniteDimensional ℂ F] {U : TopologicalSpace.Opens (ι → ℂ)}
    {S : Set (HolomorphicMap U F)}
    (hb : ∀ K ⊆ (U : Set (ι → ℂ)), IsCompact K → ∃ M : ℝ,
      ∀ f ∈ S, ∀ z ∈ K, ‖openExtension U f.val z‖ ≤ M) : IsCompact (closure S) := by
  let := FiniteDimensional.proper ℂ F
  let := UniformOnFun.t2Space_of_covering (β := F)
    (𝔖 := {K : Set U | IsCompact K}) (by
      apply eq_univ_iff_forall.mpr
      intro z
      exact mem_sUnion_of_mem (mem_singleton z) isCompact_singleton)
  have he : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set U | IsCompact K} ∘
        (fun f : HolomorphicMap U F => (f.val : U → F))) := by
    exact (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.comp
      isUniformEmbedding_subtype_val).isClosedEmbedding
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK) he
  · intro K hK
    exact (equicontinuous_of_holomorphic_bounded_on_compacts hb).equicontinuousOn K
  · intro K hK z hz
    obtain ⟨M, hM⟩ := hb {(z : ι → ℂ)} (singleton_subset_iff.mpr z.property) isCompact_singleton
    refine ⟨closedBall (0 : F) (max M 0), isCompact_closedBall _ _, ?_⟩
    intro f hf
    have h := (hM f hf z (mem_singleton _)).trans (le_max_left M 0)
    simpa using h
end SeveralComplexVariables
