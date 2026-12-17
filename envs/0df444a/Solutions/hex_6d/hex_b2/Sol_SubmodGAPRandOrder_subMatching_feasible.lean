-- Prove2me | solution 1 for SubmodGAPRandOrder.subMatching_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:39.012734+00:00
-- url     : https://prove2.me/submissions/65ffdbe9-69c8-4ee9-b709-398f3b23d5fc

import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching

open SubmodGAPRandOrder Finset
variable {n p : ℕ}

private lemma insert_degree {α δ : Type*} [DecidableEq α] [DecidableEq δ]
    (M : Finset α) (g : α → δ) (a : α)
    (h : ∀ d, (M.filter (fun e => g e = d)).card ≤ 1)
    (fresh : ∀ e ∈ M, g e ≠ g a) (d : δ) :
    ((insert a M).filter (fun e => g e = d)).card ≤ 1 := by
  by_cases hd : g a = d
  · subst d
    have he : M.filter (fun e => g e = g a) = ∅ := filter_eq_empty_iff.mpr fresh
    simp [filter_insert, he]
  · simpa [filter_insert, hd] using h d

private lemma state_matching (G : MatchingInstance n p) (t : ℕ) (π : Equiv.Perm (Fin n))
    (o : Fin n → Option (Fin p))
    (edges : ∀ k v, tentAgent t o k = some v → (π k,v) ∈ G.E) (s : ℕ) :
    G.IsMatching (alg3State t π o s) ∧
      ∀ e ∈ alg3State t π o s, (π.symm e.1).val < s := by
  induction s with
  | zero => exact ⟨(G.isMatchingOn_empty ∅).1, by simp [alg3State]⟩
  | succ s ih =>
    rcases ih with ⟨hm, htime⟩
    have keep : G.IsMatching (alg3State t π o s) ∧
        ∀ e ∈ alg3State t π o s, (π.symm e.1).val < s+1 :=
      ⟨hm, fun e he => Nat.lt_succ_of_lt (htime e he)⟩
    rw [alg3State]
    split
    next hs =>
      unfold alg3Step
      split
      next v hv =>
        split
        next hf =>
          let k : Fin n := ⟨s,hs⟩
          have hu : ∀ e ∈ alg3State t π o s, e.1 ≠ π k := by
            intro e he eq
            have := htime e he
            simpa [eq,k] using this
          refine ⟨⟨insert_subset (edges k v hv) hm.1, insert_degree _ Prod.fst (π k,v) hm.2.1 hu,
            insert_degree _ Prod.snd (π k,v) hm.2.2 hf⟩, ?_⟩
          intro e he
          rcases mem_insert.mp he with rfl | he
          · simp
          · exact keep.2 e he
        next => exact keep
      next => exact keep
    next => exact keep

theorem solution (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ)
    (hsub : IsMatchApproxSubroutine msub β) (t : ℕ) :
    ∀ r ∈ (matchRunDist G msub t).support, G.IsMatching (alg3Out t r) := by
  intro r hr
  unfold matchRunDist runDist at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨π, _, X, _, o, ho, rfl⟩ := hr
  apply (state_matching G t π o ?_ n).1
  intro k v hv
  have hprob : ∏ i, matchDraw G msub t π i (o i) ≠ 0 := ho
  have hk : matchDraw G msub t π k (o k) ≠ 0 := fun hz => hprob (prod_eq_zero (mem_univ k) hz)
  unfold tentAgent at hv
  split at hv
  next h =>
    rw [hv, matchDraw, if_pos h] at hk
    obtain ⟨x,hx,hv'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
    have hf := (hsub.2 G _).1 x hx
    by_contra hne
    have hz := hf.2.1 (π k,v) (Or.inl hne)
    have hw : (∀ d, 0 ≤ x (π k,d)) ∧ ∑ d, x (π k,d) ≤ 1 := ⟨fun d => hf.1 _, hf.2.2.1 _⟩
    simpa [PMF.mem_support_iff,selectOpt,hw,hz] using hv'
  next => contradiction
