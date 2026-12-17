-- Prove2me | solution 1 for P10ZeroGreedyExtractionTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T22:54:54.347347+00:00
-- url     : https://prove2.me/submissions/3b8f21f9-1e2f-495e-ab25-12e1db63270a

import Definitions.hex_63.hex_85.Def_P10ZeroGreedy

@[expose] public section

namespace P10ZeroGreedy

private theorem step_preserves {n : ℕ} (A : SparseBDD.Support n)
    (δ : ℕ) (U R : Finset (Fin n)) (i : Fin n)
    (h : candidateInvariant A δ U R) :
    candidateInvariant A δ (zeroStepState A δ U R i).1
      (zeroStepState A δ U R i).2 := by
  by_cases hsmall : (degreeCandidates A δ (U.erase i)).Nonempty
  · simp [candidateInvariant, zeroStepState, hsmall]
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTA, hdegree, hsub⟩
    have hTold : T ∈ degreeCandidates A δ U :=
      Finset.mem_filter.mpr ⟨hTA, hdegree,
        hsub.trans (Finset.erase_subset _ _)⟩
    exact h.2 T hTold
  · simp only [zeroStepState, if_neg hsmall]
    change (degreeCandidates A δ U).Nonempty ∧
      ∀ T ∈ degreeCandidates A δ U, insert i R ⊆ T
    constructor
    · exact h.1
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTA, hdegree, hsub⟩
      have hiT : i ∈ T := by
        by_contra hnot
        apply hsmall
        have hsubErase : T ⊆ U.erase i := by
          intro j hj
          apply Finset.mem_erase.mpr
          constructor
          · intro hji
            apply hnot
            simpa [hji] using hj
          · exact hsub hj
        exact ⟨T, Finset.mem_filter.mpr ⟨hTA, hdegree, hsubErase⟩⟩
      apply Finset.insert_subset hiT
      exact h.2 T hT

private theorem run_preserves {n : ℕ} (A : SparseBDD.Support n)
    (δ : ℕ) (vars : List (Fin n)) :
    ∀ U R, candidateInvariant A δ U R →
      candidateInvariant A δ
        (zeroRunState A δ vars (U, R)).1
        (zeroRunState A δ vars (U, R)).2 := by
  intro U R
  induction vars generalizing U R with
  | nil => intro h; exact h
  | cons i rest ih =>
      intro h
      change candidateInvariant A δ
        (zeroRunState A δ rest (zeroStepState A δ U R i)).1
        (zeroRunState A δ rest (zeroStepState A δ U R i)).2
      exact ih _ _ (step_preserves A δ U R i h)

private theorem run_shrinks {n : ℕ} (A : SparseBDD.Support n)
    (δ : ℕ) (vars : List (Fin n)) :
    ∀ U R, (zeroRunState A δ vars (U, R)).1 ⊆ U := by
  intro U R
  induction vars generalizing U R with
  | nil => intro x hx; exact hx
  | cons i rest ih =>
      intro x hx
      change x ∈ (zeroRunState A δ rest (zeroStepState A δ U R i)).1 at hx
      have hsub := ih (zeroStepState A δ U R i).1
        (zeroStepState A δ U R i).2
      have hstep : (zeroStepState A δ U R i).1 ⊆ U := by
        by_cases hsmall : (degreeCandidates A δ (U.erase i)).Nonempty
        · simp [zeroStepState, hsmall]
          exact Finset.erase_subset _ _
        · simp [zeroStepState, hsmall]
      exact hstep (hsub hx)

private theorem run_grows {n : ℕ} (A : SparseBDD.Support n)
    (δ : ℕ) (vars : List (Fin n)) :
    ∀ U R, R ⊆ (zeroRunState A δ vars (U, R)).2 := by
  intro U R
  induction vars generalizing U R with
  | nil => intro x hx; exact hx
  | cons i rest ih =>
      intro x hx
      have hsub := ih (zeroStepState A δ U R i).1
        (zeroStepState A δ U R i).2
      have hstep : R ⊆ (zeroStepState A δ U R i).2 := by
        by_cases hsmall : (degreeCandidates A δ (U.erase i)).Nonempty
        · simp [zeroStepState, hsmall]
        · simp [zeroStepState, hsmall]
      exact hsub (hstep hx)

private theorem run_processed {n : ℕ} (A : SparseBDD.Support n)
    (δ : ℕ) (vars : List (Fin n)) :
    ∀ i ∈ vars, ∀ U R,
      i ∈ (zeroRunState A δ vars (U, R)).1 →
      i ∈ (zeroRunState A δ vars (U, R)).2 := by
  intro i hmem
  induction vars generalizing i with
  | nil => simp at hmem
  | cons j rest ih =>
      intro U R hU
      rcases List.mem_cons.mp hmem with heq | hrest
      · subst i
        by_cases hsmall : (degreeCandidates A δ (U.erase j)).Nonempty
        · change j ∈ (zeroRunState A δ rest
            (zeroStepState A δ U R j)).1 at hU
          have hfinal := run_shrinks A δ rest
            (zeroStepState A δ U R j).1 (zeroStepState A δ U R j).2
          have hj : j ∈ (zeroStepState A δ U R j).1 := hfinal hU
          simp [zeroStepState, hsmall] at hj
        · have hj : j ∈ (zeroStepState A δ U R j).2 := by
            simp [zeroStepState, hsmall]
          exact (run_grows A δ rest
            (zeroStepState A δ U R j).1
            (zeroStepState A δ U R j).2) hj
      · change i ∈ (zeroRunState A δ rest
          (zeroStepState A δ U R j)).1 at hU
        exact ih i hrest
          (zeroStepState A δ U R j).1
          (zeroStepState A δ U R j).2 hU

private theorem run_returns_term {n : ℕ}
    (A : SparseBDD.Support n) (δ : ℕ)
    (h : (degreeCandidates A δ Finset.univ).Nonempty) :
    (zeroRunState A δ (List.finRange n) (Finset.univ, ∅)).1 ∈ A ∧
    ((zeroRunState A δ (List.finRange n) (Finset.univ, ∅)).1).card = δ := by
  let q := zeroRunState A δ (List.finRange n) (Finset.univ, ∅)
  have hinv : candidateInvariant A δ q.1 q.2 := by
    simpa [q] using run_preserves A δ (List.finRange n)
      Finset.univ ∅ ⟨h, by intro T hT; exact Finset.empty_subset T⟩
  have hUR : q.1 ⊆ q.2 := by
    intro i hi
    exact run_processed A δ (List.finRange n) i (by simp) Finset.univ ∅ hi
  obtain ⟨T, hT⟩ := hinv.1
  rcases Finset.mem_filter.mp hT with ⟨hTA, hdegree, hTU⟩
  have hRT : q.2 ⊆ T := hinv.2 T hT
  have hUT : q.1 ⊆ T := hUR.trans hRT
  have hEq : T = q.1 := Finset.Subset.antisymm hTU hUT
  exact ⟨by simpa [hEq] using hTA, by simpa [hEq] using hdegree⟩

private theorem counted_run {n : ℕ} (A : SparseBDD.Support n)
    (δ : ℕ) (vars : List (Fin n)) (q : Finset (Fin n) × Finset (Fin n)) :
    (zeroRunCount A δ vars q).1 = zeroRunState A δ vars q ∧
      (zeroRunCount A δ vars q).2 = vars.length := by
  induction vars generalizing q with
  | nil => simp [zeroRunCount, zeroRunState]
  | cons i rest ih =>
      cases q with
      | mk U R =>
          have h := ih (zeroStepState A δ U R i)
          simp only [zeroRunCount, zeroRunState, List.length_cons]
          exact ⟨h.1, congrArg (fun k : ℕ => k + 1) h.2⟩

end P10ZeroGreedy

theorem solution {n : ℕ} (A : SparseBDD.Support n) (δ : ℕ)
    (h : (P10ZeroGreedy.degreeCandidates A δ Finset.univ).Nonempty) :
    let q := P10ZeroGreedy.zeroRunCount A δ (List.finRange n) (Finset.univ, ∅)
    q.1.1 ∈ A ∧ q.1.1.card = δ ∧ q.2 = n := by
  dsimp only
  have hc := P10ZeroGreedy.counted_run A δ (List.finRange n) (Finset.univ, ∅)
  have hr := P10ZeroGreedy.run_returns_term A δ h
  rw [hc.1]
  exact ⟨hr.1, hr.2, by simpa using hc.2⟩

#print axioms solution
