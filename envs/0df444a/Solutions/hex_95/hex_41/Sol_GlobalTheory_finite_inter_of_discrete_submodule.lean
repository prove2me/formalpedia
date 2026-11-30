-- Prove2me | solution 1 for GlobalTheory.finite_inter_of_discrete_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:22.369266+00:00
-- url     : https://prove2.me/submissions/b82db208-7c02-4937-9f3e-1e31282eac63

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M' : Submodule ℤ E) [hM : DiscreteTopology M']
    {K : Set E} (hK : Bornology.IsBounded K) : {x : M' | (x : E) ∈ K}.Finite := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hd : DiscreteTopology M'.toAddSubgroup := hM
  have hcl : IsClosed (M' : Set E) := AddSubgroup.isClosed_of_discrete (H := M'.toAddSubgroup)
  have hdis : IsDiscrete (M' : Set E) := ⟨hM⟩
  have hfin : (K ∩ (M' : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed hdis hK hcl
  refine Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx, x.2⟩
end GlobalTheory
