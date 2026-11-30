-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteWalkGridExtremaAttainedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:29:48.759055+00:00
-- url     : https://prove2.me/submissions/25326be1-f887-4698-bcba-5446ea394930

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open Set
set_option autoImplicit false

/-- Both complementary extremum epochs of a finite nonempty walk grid
are actual indices attaining the corresponding height. -/
theorem solution (f : Nat → Real) (N : Nat) :
    let high := sSup (f '' {n : Nat | n ≤ N})
    let low := sInf (f '' {n : Nat | n ≤ N})
    let G := sSup {n : Nat | n ≤ N ∧ f n = high}
    let D := sInf {n : Nat | n ≤ N ∧ f n = low}
    G ≤ N ∧ f G = high ∧ D ≤ N ∧ f D = low ∧
      (∀ k ≤ N, f k ≤ high ∧ low ≤ f k) := by
  dsimp only
  let S : Set Nat := {n | n ≤ N}
  have hS : S.Finite := Set.finite_Iic N
  have hn : S.Nonempty := ⟨0,Nat.zero_le N⟩
  have hF : (f '' S).Finite := hS.image f
  have hFn : (f '' S).Nonempty := hn.image f
  let high := sSup (f '' S)
  let low := sInf (f '' S)
  let Gs := {n : Nat | n ≤ N ∧ f n = high}
  let Ds := {n : Nat | n ≤ N ∧ f n = low}
  classical
  let T := hF.toFinset
  have hT : T.Nonempty := by
    obtain ⟨x,hx⟩ := hFn
    exact ⟨x,hF.mem_toFinset.mpr hx⟩
  have hmax : T.max' hT = high := by
    apply le_antisymm
    · exact le_csSup hF.bddAbove (hF.mem_toFinset.mp (Finset.max'_mem T hT))
    · apply csSup_le hFn
      intro x hx
      exact Finset.le_max' T x (hF.mem_toFinset.mpr hx)
  have hmin : T.min' hT = low := by
    apply le_antisymm
    · apply le_csInf hFn
      intro x hx
      exact Finset.min'_le T x (hF.mem_toFinset.mpr hx)
    · exact csInf_le hF.bddBelow (hF.mem_toFinset.mp (Finset.min'_mem T hT))
  have hG : Gs.Nonempty := by
    obtain ⟨k,hk,he⟩ := hF.mem_toFinset.mp (Finset.max'_mem T hT)
    exact ⟨k,hk,he.trans hmax⟩
  have hD : Ds.Nonempty := by
    obtain ⟨k,hk,he⟩ := hF.mem_toFinset.mp (Finset.min'_mem T hT)
    exact ⟨k,hk,he.trans hmin⟩
  have hGb : BddAbove Gs := ⟨N,fun _ h => h.1⟩
  have hGmem : sSup Gs ∈ Gs := Nat.sSup_mem hG hGb
  have hDmem : sInf Ds ∈ Ds := Nat.sInf_mem hD
  exact ⟨hGmem.1,hGmem.2,hDmem.1,hDmem.2,fun k hk =>
    ⟨le_csSup hF.bddAbove ⟨k,hk,rfl⟩,csInf_le hF.bddBelow ⟨k,hk,rfl⟩⟩⟩
