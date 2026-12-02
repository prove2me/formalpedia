-- Prove2me | solution 1 for ComplexityUnpred.Catalytic.observation_4_17
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:28:08.091594+00:00
-- url     : https://prove2.me/submissions/b47497cc-4b07-4fcc-bdb9-ea4b99099442

import Mathlib
import Definitions.hex_22.hex_ff.Def_ComplexityUnpred_Catalytic_LossyCoding

section
namespace ComplexityUnpred.Catalytic.Dev.O417

lemma snocLabel_eq_iff {ℓ : ℕ} (σ : Fin ℓ → Bool) (b : Bool) (l : Fin (ℓ + 1) → Bool) :
    snocLabel σ b = l ↔ σ = initLabel l ∧ b = l (Fin.last ℓ) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · funext i; simp [initLabel, snocLabel]
    · simp [snocLabel]
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snocLabel]
    · simp [snocLabel, initLabel]

lemma run_succ {n ℓ : ℕ} (M : InPlaceMachine n ℓ) (t : ℕ) (c : (Fin n → Bool) × (Fin ℓ → Bool)) :
    M.run (t + 1) c = M.step (M.run t c) := by
  simp [InPlaceMachine.run, Function.iterate_succ_apply']

end ComplexityUnpred.Catalytic.Dev.O417

namespace ComplexityUnpred.Catalytic

theorem chk_observation_4_17 {n ℓ : ℕ} (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ)
    (hM : M.ComputesDext D) (v : Fin n → Bool) (l : Fin (ℓ + 1) → Bool) :
    (lossyGraph C D M).EdgeExists v l ↔
      (∃ y ∈ NonSol C D, ∃ t < M.time (snocBit (C y) (l (Fin.last ℓ))),
          M.run t (snocBit (C y) (l (Fin.last ℓ)), M.start) = (v, initLabel l)) ∧
        (M.step (v, initLabel l)).1 ≠ v := by
  unfold HypercubeDigraph.EdgeExists lossyGraph
  simp only [Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range, Finset.mem_val,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨x, hx, b, t, ht, rfl⟩, h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [Dev.O417.snocLabel_eq_iff] at h2
    obtain ⟨hσ, hb⟩ := h2
    subst hb
    have hrun : M.run t (snocBit (C x) (l (Fin.last ℓ)), M.start) = (v, initLabel l) :=
      Prod.ext h1 hσ
    refine ⟨⟨x, hx, t, ht, hrun⟩, ?_⟩
    rw [Dev.O417.run_succ, hrun] at h3
    exact h3
  · rintro ⟨⟨x, hx, t, ht, hrun⟩, hne⟩
    refine ⟨_, ⟨x, hx, l (Fin.last ℓ), t, ht, rfl⟩, ?_, ?_, ?_⟩
    · simp only [hrun]
    · simp only [hrun]
      exact (Dev.O417.snocLabel_eq_iff _ _ _).mpr ⟨rfl, rfl⟩
    · simp only [Dev.O417.run_succ, hrun]
      exact hne

end ComplexityUnpred.Catalytic
end

theorem solution : type_of% @ComplexityUnpred.Catalytic.chk_observation_4_17 := @ComplexityUnpred.Catalytic.chk_observation_4_17
