-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P10.monotone_parameter_minimax
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:14.755089+00:00
-- url     : https://prove2.me/submissions/406c43bd-29a4-41e8-bb25-d1fb937c6539

import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.EReal.Basic

set_option autoImplicit false
open Set

private theorem p2m_minimum_of_lsc
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (g : X → EReal) (hg : LowerSemicontinuous g) :
    ∃ x, g x = ⨅ z, g z := by
  obtain ⟨x, _, hx⟩ :=
    (hg.lowerSemicontinuousOn Set.univ).exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set X).Nonempty) isCompact_univ
  have hle : ∀ z, g x ≤ g z := by
    simpa only [isMinOn_iff, Set.mem_univ, forall_const] using hx
  exact ⟨x, le_antisymm (le_iInf hle) (iInf_le g x)⟩

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (Y : Set ℝ) (hY : Y.Nonempty) (f : X → Y → EReal)
    (hlsc : ∀ y, LowerSemicontinuous (fun x => f x y))
    (hmonotone : (∀ x, Monotone (f x)) ∨ (∀ x, Antitone (f x))) :
    (∀ y, ∃ x, f x y = ⨅ z, f z y) ∧
    (∃ x, (⨆ y, f x y) = ⨅ z, ⨆ y, f z y) ∧
    (⨆ y, ⨅ x, f x y) = (⨅ x, ⨆ y, f x y) := by
  classical
  have hmin : ∀ y, ∃ x, f x y = ⨅ z, f z y :=
    fun y => p2m_minimum_of_lsc (fun x => f x y) (hlsc y)
  refine ⟨hmin,
    p2m_minimum_of_lsc (fun x => ⨆ y, f x y) (lowerSemicontinuous_iSup hlsc), ?_⟩
  refine le_antisymm (iSup_iInf_le_iInf_iSup (fun y x => f x y)) ?_
  let a : EReal := ⨆ y, ⨅ x, f x y
  let C : Y → Set X := fun y => {x | f x y ≤ a}
  have hclosed : ∀ y, IsClosed (C y) := fun y => (hlsc y).isClosed_preimage a
  have hnonempty : ∀ y, (C y).Nonempty := by
    intro y
    obtain ⟨x, hx⟩ := hmin y
    refine ⟨x, ?_⟩
    change f x y ≤ a
    rw [hx]
    exact le_iSup (fun y => ⨅ x, f x y) y
  have hdir : Directed (· ⊇ ·) C := by
    intro y z
    rcases hmonotone with hm | hm
    · by_cases hyz : y ≤ z
      · refine ⟨z, ?_, Set.Subset.rfl⟩
        intro x hx
        exact (hm x hyz).trans hx
      · refine ⟨y, Set.Subset.rfl, ?_⟩
        intro x hx
        exact (hm x (le_of_not_ge hyz)).trans hx
    · by_cases hyz : y ≤ z
      · refine ⟨y, Set.Subset.rfl, ?_⟩
        intro x hx
        exact (hm x hyz).trans hx
      · refine ⟨z, ?_, Set.Subset.rfl⟩
        intro x hx
        exact (hm x (le_of_not_ge hyz)).trans hx
  letI : Nonempty Y := ⟨⟨hY.choose, hY.choose_spec⟩⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir
      hnonempty (fun y => (hclosed y).isCompact) hclosed
  exact (iInf_le (fun z => ⨆ y, f z y) x).trans
    (iSup_le fun y => Set.mem_iInter.mp hx y)
