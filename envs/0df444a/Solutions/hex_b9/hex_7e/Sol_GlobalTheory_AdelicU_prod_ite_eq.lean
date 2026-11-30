-- Prove2me | solution 1 for GlobalTheory.AdelicU.prod_ite_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:03.692747+00:00
-- url     : https://prove2.me/submissions/f9491e98-bdb8-4f7a-b752-cca23b6bfd8e

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {G ι κ : Type} {H : ι → Type} {P : κ → Type} [Group G] [∀ i, Group (H i)] [∀ k, Group (P k)]
  (p : ∀ i, G →* H i) (q : ∀ k, G →* P k) (K : ∀ k, Subgroup (P k))
variable [TopologicalSpace G] [∀ i, TopologicalSpace (H i)] [∀ k, TopologicalSpace (P k)]
variable [Fintype ι] [MeasurableSpace G] [∀ i, MeasurableSpace (H i)] [∀ k, MeasurableSpace (P k)]
variable {p q K} {μi : ∀ i, Measure (H i)} {μf : ∀ k, Measure (P k)} {μ : Measure G}
omit [∀ k, TopologicalSpace (P k)]
open Classical
namespace GlobalTheory.AdelicU
theorem _root_.solution {S S' : Finset κ} (h : S ⊆ S') (hS : ∀ k ∉ S, μf k (K k) = 1) (B : ∀ k, Set (P k)) :
    ∏ k ∈ S', μf k (if k ∈ S then B k else K k) = ∏ k ∈ S, μf k (B k) :=
  (Finset.prod_subset h fun k _ hk => by rw [if_neg hk, hS k hk]).symm.trans
    (Finset.prod_congr rfl fun k hk => by rw [if_pos hk])
end GlobalTheory.AdelicU
