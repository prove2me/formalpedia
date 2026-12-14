-- Prove2me | solution 1 for BipDijoin.claim_5_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:19:00.130655+00:00
-- url     : https://prove2.me/submissions/03ad98c7-9007-421b-a2cd-410db30e60c1

import Mathlib
import Definitions.hex_0f.hex_3b.Def_BipDijoin_BipGraph
import Definitions.hex_31.hex_6a.Def_BipDijoin_IsMatching
import Definitions.hex_af.hex_46.Def_BipDijoin_IsStrongEnd

set_option autoImplicit false

open BipDijoin

theorem solution (G : BipGraph) (hG : G.WF) (hs : G.Simple) (M : Finset ℕ) (hM : G.IsMatching M)
    (U : Finset ℕ) (hU : G.IsSinkEnd U) (σ : ℕ) (hσ : U.card ≤ σ) :
    G.vol M U ≤ σ ^ 2 := by
  obtain ⟨hsize, N, _, _, hsink⟩ := hU
  have bound (v : ℕ) (hv : v ∈ U) : G.outdeg M v ≤ U.card := by
    unfold BipGraph.outdeg
    by_cases hl : G.isLeft v = true
    · have noRev : M.filter (fun e => G.hd e = v) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro e he heq
        have hr := (hG e (hM.1 he)).2.2.2
        rw [heq, hl] at hr
        contradiction
      rw [noRev, Finset.card_empty, Nat.add_zero]
      refine Finset.card_le_card_of_injOn G.hd ?_ ?_
      · intro e he
        obtain ⟨heG, het⟩ := Finset.mem_filter.mp he
        exact hsink v hv (G.hd e) (hG e heG).2.1 (Or.inl ⟨e, heG, het, rfl⟩)
      · intro e he f hf heq
        obtain ⟨heG, het⟩ := Finset.mem_filter.mp he
        obtain ⟨hfG, hft⟩ := Finset.mem_filter.mp hf
        exact hs e heG f hfG (het.trans hft.symm) heq
    · have noFwd : G.E.filter (fun e => G.tl e = v) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro e he heq
        exact hl (heq ▸ (hG e he).2.2.1)
      rw [noFwd, Finset.card_empty, Nat.zero_add]
      refine le_trans (Finset.card_le_one.mpr ?_) (le_trans (by decide : 1 ≤ 2) hsize)
      intro e he f hf
      obtain ⟨heM, heh⟩ := Finset.mem_filter.mp he
      obtain ⟨hfM, hfh⟩ := Finset.mem_filter.mp hf
      by_contra hne
      exact (hM.2 e heM f hfM hne).2.1 (heh.trans hfh.symm)
  calc
    G.vol M U ≤ ∑ _v ∈ U, U.card := Finset.sum_le_sum bound
    _ = U.card * U.card := by simp
    _ ≤ σ ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hσ hσ
