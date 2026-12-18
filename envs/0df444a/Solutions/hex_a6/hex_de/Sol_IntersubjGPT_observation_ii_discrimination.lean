-- Prove2me | solution 1 for IntersubjGPT.observation_ii_discrimination
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:46:35.018854+00:00
-- url     : https://prove2.me/submissions/ef0d5888-0ae3-44c4-beb0-dde8a198cff0

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_04.hex_b4.Thm_IntersubjGPT_general_inclusions

open IntersubjGPT

/-- The set of measurements `M_S(X)` is closed in the product topology on `X → S → ℝ`. -/
private lemma meas_isClosed {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    (X : Type*) [Fintype X] : IsClosed (Meas (effects S) 1 X) := by
  have hev : ∀ (x : X) (r : S), Continuous fun A : X → S → ℝ => A x r := fun x r =>
    (continuous_apply r).comp (continuous_apply x)
  have h1 : IsClosed {A : X → S → ℝ | ∀ x, A x ∈ effects S} := by
    have e : {A : X → S → ℝ | ∀ x, A x ∈ effects S} = ⋂ x : X, {A | A x ∈ effects S} := by
      ext A; simp
    rw [e]
    refine isClosed_iInter fun x => ?_
    have e2 : {A : X → S → ℝ | A x ∈ effects S} =
        (⋂ (s : S) (t : S) (r : S) (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1)
          (_ : (r : E) = θ • (s : E) + (1 - θ) • (t : E)),
            {A : X → S → ℝ | A x r = θ * A x s + (1 - θ) * A x t}) ∩
        ((⋂ r : S, {A : X → S → ℝ | 0 ≤ A x r}) ∩ (⋂ r : S, {A : X → S → ℝ | A x r ≤ 1})) := by
      ext A; simp [effects, IsAffineOn, Pi.le_def]
    rw [e2]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun r =>
        isClosed_iInter fun θ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_iInter fun _ =>
            isClosed_eq (hev x r) (((hev x s).const_mul θ).add ((hev x t).const_mul (1 - θ)))
    · exact isClosed_iInter fun r => isClosed_le continuous_const (hev x r)
    · exact isClosed_iInter fun r => isClosed_le (hev x r) continuous_const
  have h2 : IsClosed {A : X → S → ℝ | ∑ x, A x = 1} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun x _ => continuous_apply x
  have : Meas (effects S) 1 X = {A : X → S → ℝ | ∀ x, A x ∈ effects S} ∩
      {A : X → S → ℝ | ∑ x, A x = 1} := by
    ext A; simp [Meas, IsMeasurement]
  rw [this]
  exact h1.inter h2

/-- The set of measurements `M_S(X)` is compact (Tychonoff). -/
private lemma meas_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    (X : Type*) [Fintype X] : IsCompact (Meas (effects S) 1 X) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : X => Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (meas_isClosed S X) ?_
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro x r
  have hx := hA.1 x
  exact ⟨hx.2.1 r, hx.2.2 r⟩

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (s : X → Sys.S) (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    ∃ A ∈ Meas (effects Sys.S) 1 X, IsIntersubjective (effects Sys.S) 1 A ∧
      ∀ B ∈ Meas (effects Sys.S) 1 X, successProb B s p ≤ successProb A s p := by
  classical
  -- the success probability as a continuous linear functional on `X → S → ℝ`
  let l : (X → Sys.S → ℝ) →L[ℝ] ℝ :=
    ∑ x, p x • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sys.S => ℝ) (s x)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Sys.S → ℝ) x))
  have hl : ∀ B : X → Sys.S → ℝ, l B = successProb B s p := by
    intro B
    simp [l, successProb]
  set K := Meas (effects Sys.S) 1 X with hKdef
  have hK : IsCompact K := meas_isCompact Sys.S X
  -- `K` is nonempty: the trivial measurement `(1, 0, …, 0)`
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  obtain ⟨x₀⟩ := hXne
  have hKne : K.Nonempty := by
    refine ⟨fun x => if x = x₀ then 1 else 0, ?_, ?_⟩
    · intro x
      by_cases hx : x = x₀
      · simp only [hx, if_true]
        refine ⟨?_, ?_, le_refl _⟩
        · intro a b c θ _ _ _
          simp
        · intro r; simp
      · simp only [hx, if_false]
        refine ⟨?_, le_refl _, ?_⟩
        · intro a b c θ _ _ _
          simp
        · intro r; simp
    · simp
  -- a maximizer of `l` on `K`
  obtain ⟨z, hzK, hz⟩ := hK.exists_isMaxOn hKne l.continuous.continuousOn
  have hexp : IsExposed ℝ K ({ y ∈ K | ∀ w ∈ K, l w ≤ l y }) := fun _ => ⟨l, rfl⟩
  -- Krein–Milman: the (compact, nonempty) face of maximizers has an extreme point
  obtain ⟨A, hA⟩ := (hexp.isCompact hK).extremePoints_nonempty ⟨z, hzK, hz⟩
  have hAext : A ∈ K.extremePoints ℝ := hexp.isExtreme.extremePoints_subset_extremePoints hA
  have hAK : A ∈ K := hA.1.1
  refine ⟨A, hAK, (general_inclusions Sys A hAK).2.2 hAext, ?_⟩
  intro B hB
  rw [← hl, ← hl]
  exact hA.1.2 B hB
