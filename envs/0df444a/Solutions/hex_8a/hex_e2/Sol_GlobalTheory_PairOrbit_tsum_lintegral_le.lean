-- Prove2me | solution 1 for GlobalTheory.PairOrbit.tsum_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:19:22.069861+00:00
-- url     : https://prove2.me/submissions/13565598-22de-4252-8b4c-f99dd00a02a1

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
namespace GlobalTheory.PairOrbit
theorem _root_.solution {X G I J : Type} [MeasurableSpace X] [Countable G] [Countable I] [Countable J]
    (μ : Measure X) (t : G → X → X) (D : I → Set X) (D' : J → Set X) (f : I → X → ENNReal) (f' : J → X → ENNReal)
    (R : I → J → G → Prop) (ht : ∀ γ, MeasurePreserving (t γ) μ μ) (he : ∀ γ, MeasurableEmbedding (t γ))
    (hD : ∀ i, MeasurableSet (D i)) (hD' : ∀ j, MeasurableSet (D' j))
    (hf : ∀ i j γ, R i j γ → ∀ x ∈ D i, f i x = f' j (t γ x))
    (hc : ∀ i, ∀ x ∈ D i, ∃ j γ, R i j γ ∧ t γ x ∈ D' j)
    (hu : ∀ j i i' γ γ' x x', R i j γ → R i' j γ' → x ∈ D i → x' ∈ D i' → t γ x = t γ' x' → i = i' ∧ γ = γ') :
    ∑' i, ∫⁻ x in D i, f i x ∂μ ≤ ∑' j, ∫⁻ x in D' j, f' j x ∂μ := by
  let A : I → J → G → Set X := fun i j γ => {x | R i j γ ∧ x ∈ D i ∧ t γ x ∈ D' j}
  have hA : ∀ i j γ, MeasurableSet (A i j γ) := fun i j γ =>
    (MeasurableSet.const _).inter ((hD i).inter ((he γ).measurable (hD' j)))
  have h1 : ∀ i, ∫⁻ x in D i, f i x ∂μ ≤ ∑' j, ∑' γ, ∫⁻ x in t γ '' A i j γ, f' j x ∂μ := by
    intro i
    have hsub : D i ⊆ ⋃ j, ⋃ γ, A i j γ := fun x hx => by
      obtain ⟨j, γ, h, h'⟩ := hc i x hx
      exact Set.mem_iUnion₂.2 ⟨j, γ, h, hx, h'⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans
      (ENNReal.tsum_le_tsum fun j => (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun γ => ?_)))
    rw [← (ht γ).setLIntegral_comp_emb (he γ)]
    exact (setLIntegral_congr_fun (hA i j γ) fun x hx => hf i j γ hx.1 x hx.2.1).le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ENNReal.tsum_prod (f := fun i γ => ∫⁻ x in t γ '' A i j γ, f' j x ∂μ),
    ← lintegral_iUnion (s := fun p : I × G => t p.2 '' A p.1 j p.2)
      (fun p => (he p.2).measurableSet_image.2 (hA _ _ _))]
  · refine lintegral_mono_set (Set.iUnion_subset fun p => ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2
  · intro p q hpq
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    obtain ⟨h1, h2⟩ := hu j p.1 q.1 p.2 q.2 x x' hx.1 hx'.1 hx.2.1 hx'.2.1 h.symm
    exact hpq (Prod.ext h1 h2)
end GlobalTheory.PairOrbit
