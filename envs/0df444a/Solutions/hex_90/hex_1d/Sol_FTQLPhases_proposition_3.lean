-- Prove2me | solution 1 for FTQLPhases.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:54:26.539486+00:00
-- url     : https://prove2.me/submissions/feb4d8ca-f8b0-43df-92b7-6e607adbcc52

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Proposition 3, p. 38 (Appendix F 1).
Any stabilizer code with measured generators `S_{sel i}`, any excitation graph `Γ` in which every
vertex lies in an edge (the requirement of Appendix F 1, used in the proof), `Θ` the induced qudit
graph. No geometric locality or asymptotics.
-/

open Matrix

open FTQLPhases
/-- A nonzero symplectic product forces the two supports to meet. -/
private lemma symp_ne_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]
    (v w : PauliVec V d) (h : symp v w ≠ 0) : ∃ q, v q ≠ 0 ∧ w q ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  unfold symp
  apply Finset.sum_eq_zero
  intro q _
  by_cases hv : v q = 0
  · simp [hv]
  · have hw := hc q hv
    simp [hw]

/-- **Proposition 3.** If the supports of two Pauli operators are mutually disconnected on `Θ`,
then the supports of their syndromes are mutually disconnected on `Γ`. -/
theorem solution {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]
    (Cd : StabCode V d) (S : SSData V d Cd) (hΓ : ∀ s, ∃ s', S.Γ.Adj s s')
    (P₁ P₂ : PauliVec V d) (h : MutDisconnected S.Θ (pvSupp P₁) (pvSupp P₂)) :
    MutDisconnected S.Γ (S.synSupp (Cd.synd S.sel P₁)) (S.synSupp (Cd.synd S.sel P₂)) := by
  obtain ⟨hdisj, hnoadj⟩ := h
  have key : ∀ s₁ s₂ q₁ q₂, S.Γ.Adj s₁ s₂ → q₁ ∈ pvSupp P₁ → q₂ ∈ pvSupp P₂ →
      q₁ ∈ pvSupp (Cd.gen (S.sel s₁)) ∪ pvSupp (Cd.gen (S.sel s₂)) →
      q₂ ∈ pvSupp (Cd.gen (S.sel s₁)) ∪ pvSupp (Cd.gen (S.sel s₂)) → False := by
    intro s₁ s₂ q₁ q₂ hadj h1 h2 hq1 hq2
    by_cases hq : q₁ = q₂
    · subst hq
      exact Finset.disjoint_left.mp hdisj h1 h2
    · apply hnoadj q₁ h1 q₂ h2
      rw [SSData.Θ, SimpleGraph.fromRel_adj]
      exact ⟨hq, Or.inl ⟨s₁, s₂, hadj, hq1, hq2⟩⟩
  have hsupp : ∀ (P : PauliVec V d) (i : Fin S.m'), i ∈ S.synSupp (Cd.synd S.sel P) →
      ∃ q, q ∈ pvSupp (Cd.gen (S.sel i)) ∧ q ∈ pvSupp P := by
    intro P i hi
    have hi' : symp (Cd.gen (S.sel i)) P ≠ 0 := by
      unfold SSData.synSupp at hi
      rw [Finset.mem_filter] at hi
      exact hi.2
    obtain ⟨q, hq1, hq2⟩ := symp_ne_zero _ _ hi'
    exact ⟨q, by simp [pvSupp, hq1], by simp [pvSupp, hq2]⟩
  constructor
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    obtain ⟨q₁, hq₁g, hq₁P⟩ := hsupp P₁ i hi1
    obtain ⟨q₂, hq₂g, hq₂P⟩ := hsupp P₂ i hi2
    obtain ⟨s', hs'⟩ := hΓ i
    exact key i s' q₁ q₂ hs' hq₁P hq₂P (Finset.mem_union_left _ hq₁g)
      (Finset.mem_union_left _ hq₂g)
  · intro i hi j hj hadj
    obtain ⟨q₁, hq₁g, hq₁P⟩ := hsupp P₁ i hi
    obtain ⟨q₂, hq₂g, hq₂P⟩ := hsupp P₂ j hj
    exact key i j q₁ q₂ hadj hq₁P hq₂P (Finset.mem_union_left _ hq₁g)
      (Finset.mem_union_right _ hq₂g)
