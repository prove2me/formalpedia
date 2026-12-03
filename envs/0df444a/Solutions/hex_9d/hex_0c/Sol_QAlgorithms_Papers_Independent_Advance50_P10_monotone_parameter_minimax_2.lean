-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Advance50.P10.monotone_parameter_minimax
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:52.994161+00:00
-- url     : https://prove2.me/submissions/79e48302-f5a9-4767-8c9f-9853ed3ab981

import Definitions.hex_5b.hex_fc.Def_QAlgorithms_Papers_Independent_Advance50_P10

set_option autoImplicit false

namespace P2MParameterMinimax20261203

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

theorem parameter {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (Y : Set ℝ) (hY : Y.Nonempty) (f : X → Y → EReal)
    (hlsc : ∀ y, LowerSemicontinuous (fun x => f x y))
    (hmonotone : (∀ x, Monotone (f x)) ∨ (∀ x, Antitone (f x))) :
    (∀ y, ∃ x, f x y = ⨅ z, f z y) ∧
    (∃ x, (⨆ y, f x y) = ⨅ z, ⨆ y, f z y) ∧
    (⨆ y, ⨅ x, f x y) = (⨅ x, ⨆ y, f x y) := by
  classical
  letI : Nonempty Y := hY.to_subtype
  apply extended f hlsc
  intro s
  by_cases hs : s.Nonempty
  · rcases hmonotone with hm | ha
    · have hbound : ∀ x, (⨆ y : {y // y ∈ s}, f x y.1) ≤ f x (s.max' hs) := by
        intro x
        exact iSup_le fun y => hm x (s.le_max' y.1 y.2)
      exact (iInf_mono hbound).trans (le_iSup (fun y => ⨅ x, f x y) (s.max' hs))
    · have hbound : ∀ x, (⨆ y : {y // y ∈ s}, f x y.1) ≤ f x (s.min' hs) := by
        intro x
        exact iSup_le fun y => ha x (s.min'_le y.1 y.2)
      exact (iInf_mono hbound).trans (le_iSup (fun y => ⨅ x, f x y) (s.min' hs))
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp

end P2MParameterMinimax20261203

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

/-- Corollary A.2, PDF p.11: a common monotonicity direction for all x.
The order codomain is the extended real line, as confirmed from the original PDF. -/
theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (Y : Set ℝ) (hY : Y.Nonempty) (f : X → Y → EReal)
    (hlsc : ∀ y, LowerSemicontinuous (fun x => f x y))
    (hmonotone : (∀ x, Monotone (f x)) ∨ (∀ x, Antitone (f x))) :
    (∀ y, ReachesMinimum (fun x => f x y)) ∧
    ReachesMinimum (fun x => ⨆ y, f x y) ∧
    (⨆ y, ⨅ x, f x y) = (⨅ x, ⨆ y, f x y) := by
  simpa only [ReachesMinimum] using
    P2MParameterMinimax20261203.parameter Y hY f hlsc hmonotone

end
