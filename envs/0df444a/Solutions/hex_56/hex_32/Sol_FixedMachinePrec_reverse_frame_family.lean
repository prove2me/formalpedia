-- Prove2me | solution 1 for FixedMachinePrec.reverse_frame_family
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-30T10:12:29.208167+00:00
-- url     : https://prove2.me/submissions/4380781a-29d8-43bb-b072-0757bdaa8bde

import Mathlib
import Definitions.hex_b1.hex_5d.Def_FixedMachinePrec_GenerateFamily

open FixedMachinePrec in
theorem solution {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ) (hr : IsTopoRank p rank) (m k : ℕ) :
    family (fun x y => p y x) (fun x => N+1-rank x) m k = family p rank m k := by
  have transfer (q : Fin N → Fin N → Prop) [DecidableRel q] (s : Fin N → ℕ)
      (hs : ∀ x, 1 ≤ s x ∧ s x ≤ N) :
      family q s m k ⊆ family (fun x y => q y x) (fun x => N + 1 - s x) m k := by
    have translate (f : Formula N) (hv : f.Valid m) :
        ∃ g : Formula N, g.Valid m ∧ g.leaves = f.leaves ∧
          g.eval (fun x y => q y x) (fun x => N + 1 - s x) = f.eval q s := by
      induction f with
      | atom a =>
        cases a with
        | univ => exact ⟨.atom .univ, hv, rfl, rfl⟩
        | empty => exact ⟨.atom .empty, hv, rfl, rfl⟩
        | boundary A => exact ⟨.atom (.boundary A), hv, rfl, rfl⟩
        | pred A => exact ⟨.atom (.succ A), hv, rfl, rfl⟩
        | succ A => exact ⟨.atom (.pred A), hv, rfl, rfl⟩
        | weakPred A => exact ⟨.atom (.weakSucc A), hv, rfl, rfl⟩
        | weakSucc A => exact ⟨.atom (.weakPred A), hv, rfl, rfl⟩
        | rankSuffix t =>
          have ht : 1 ≤ t ∧ t ≤ N + 1 := hv
          have hrev : 1 ≤ N + 2 - t ∧ N + 2 - t ≤ N + 1 := by omega
          refine ⟨.compl (.atom (.rankSuffix (N + 2 - t))), hrev, rfl, ?_⟩
          ext x
          have hx := hs x
          simp only [Formula.eval, Atom.eval, Atom.rankSuffixSet,
            Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
          omega
      | union f g ihf ihg =>
        obtain ⟨f', hf, hfl, hfe⟩ := ihf hv.1
        obtain ⟨g', hg, hgl, hge⟩ := ihg hv.2
        exact ⟨.union f' g', ⟨hf, hg⟩, by simp only [Formula.leaves, hfl, hgl],
          by simp only [Formula.eval, hfe, hge]⟩
      | inter f g ihf ihg =>
        obtain ⟨f', hf, hfl, hfe⟩ := ihf hv.1
        obtain ⟨g', hg, hgl, hge⟩ := ihg hv.2
        exact ⟨.inter f' g', ⟨hf, hg⟩, by simp only [Formula.leaves, hfl, hgl],
          by simp only [Formula.eval, hfe, hge]⟩
      | compl f ih =>
        obtain ⟨f', hf, hfl, hfe⟩ := ih hv
        exact ⟨.compl f', hf, hfl, by simp only [Formula.eval, hfe]⟩
    intro S hS
    simp only [family, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨f, hf, hle, heval⟩ := hS
    obtain ⟨g, hg, hgLeaves, hgEval⟩ := translate f hf
    exact ⟨g, hg, hgLeaves ▸ hle, hgEval.trans heval⟩
  have reversedBounds (x : Fin N) : 1 ≤ N + 1 - rank x ∧ N + 1 - rank x ≤ N := by
    have hx := hr.1 x
    omega
  have reversedTwice : (fun x : Fin N => N + 1 - (N + 1 - rank x)) = rank := by
    funext x
    have hx := hr.1 x
    omega
  apply Finset.Subset.antisymm
  · simpa only [reversedTwice] using
      (transfer (fun x y => p y x) (fun x => N + 1 - rank x) reversedBounds)
  · exact transfer p rank hr.1
