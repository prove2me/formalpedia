-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P10.extended_minimax_from_finite_subsets
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:55.382158+00:00
-- url     : https://prove2.me/submissions/831d90c9-6a2a-4c05-84ff-58d7e883889f

import Definitions.hex_5b.hex_fc.Def_QAlgorithms_Papers_Independent_Advance50_P10

set_option autoImplicit false

namespace P2MFiniteMinimax20261203

theorem attains {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (g : X → EReal) (hg : LowerSemicontinuous g) :
    ∃ x, g x = ⨅ z, g z := by
  obtain ⟨x, _, hx⟩ := (hg.lowerSemicontinuousOn Set.univ).exists_isMinOn
    Set.univ_nonempty isCompact_univ
  refine ⟨x, le_antisymm ?_ (iInf_le _ x)⟩
  exact le_iInf fun z => (isMinOn_iff.mp hx) z (Set.mem_univ z)

theorem extended {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [Nonempty Y] (f : X → Y → EReal)
    (hlsc : ∀ y, LowerSemicontinuous (fun x => f x y))
    (hfinite : ∀ s : Finset Y,
      (⨅ x, ⨆ y : {y // y ∈ s}, f x y.1) ≤ ⨆ y, ⨅ x, f x y) :
    (∀ y, ∃ x, f x y = ⨅ z, f z y) ∧
    (∃ x, (⨆ y, f x y) = ⨅ z, ⨆ y, f z y) ∧
    (⨆ y, ⨅ x, f x y) = (⨅ x, ⨆ y, f x y) := by
  have hsup : LowerSemicontinuous (fun x => ⨆ y, f x y) :=
    lowerSemicontinuous_iSup hlsc
  refine ⟨fun y => attains _ (hlsc y), attains _ hsup, ?_⟩
  apply le_antisymm (iSup_iInf_le_iInf_iSup (fun y x => f x y))
  let a : EReal := ⨆ y, ⨅ x, f x y
  have hclosed : ∀ y, IsClosed {x | f x y ≤ a} :=
    fun y => (hlsc y).isClosed_preimage a
  have hfip : ∀ s : Finset Y, (⋂ y ∈ s, {x | f x y ≤ a}).Nonempty := by
    intro s
    have hs : LowerSemicontinuous (fun x => ⨆ y : {y // y ∈ s}, f x y.1) :=
      lowerSemicontinuous_iSup fun y => hlsc y.1
    obtain ⟨x, hx⟩ := attains _ hs
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro y hy
    exact (le_iSup (fun z : {z // z ∈ s} => f x z.1) ⟨y, hy⟩).trans
      (hx.trans_le (hfinite s))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfip
  exact (iInf_le (fun z => ⨆ y, f z y) x).trans
    (iSup_le fun y => Set.mem_iInter.mp hx y)

end P2MFiniteMinimax20261203

noncomputable section

open scoped Matrix ComplexOrder ComplexConjugate ENNReal Topology

open Filter Set MeasureTheory

open QAlgorithms.Papers.Independent.Advance50.P10

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)

open QAlgorithms.Papers.Independent.Information100.P58 (Operator)

open QAlgorithms.Papers.Independent.Information100.P60 (copies)

open QAlgorithms.Papers.Independent.Information100.P07 (positivePart)

open QAlgorithms.Papers.Independent.Dependency50.P18 (logBits)

open QAlgorithms.Papers.Independent.Dependency50.P25 (extendedIntegral)

open QAlgorithms.Papers.Independent.Dependency50.P35 (maxRelative)

open QAlgorithms.Papers.Independent.Bridge50.P45 (tensorEntries lifted comparison)

-- Density subtypes below reuse the frozen PSD/trace-one predicate directly.

-- The source uses Borel laws, with the weak topology on probability measures.

attribute [local instance] QAlgorithms.Papers.Independent.Advance50.P10.densityMeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Advance50.P10.densityBorelSpace

/-- Lemma A.1, PDF p.11: the extended minimax lemma reproduced from Komiya's proof.
All infima appearing in (39), including each fixed-y infimum, actually attain minima.
No separation condition on X is assumed. -/
theorem solution {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [Nonempty Y] (f : X → Y → EReal)
    (hlsc : ∀ y, LowerSemicontinuous (fun x => f x y))
    (hfinite : ∀ s : Finset Y,
      (⨅ x, ⨆ y : {y // y ∈ s}, f x y.1) ≤ ⨆ y, ⨅ x, f x y) :
    (∀ y, ReachesMinimum (fun x => f x y)) ∧
    ReachesMinimum (fun x => ⨆ y, f x y) ∧
    (⨆ y, ⨅ x, f x y) = (⨅ x, ⨆ y, f x y) := by
  simpa only [ReachesMinimum] using
    P2MFiniteMinimax20261203.extended f hlsc hfinite

end
