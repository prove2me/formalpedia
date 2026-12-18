-- Prove2me | solution 1 for IntersubjGPT.observation_i_tomography
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:49.516538+00:00
-- url     : https://prove2.me/submissions/a20472e5-a299-4716-ae69-8a7e6b8c4a9e

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_04.hex_b4.Thm_IntersubjGPT_general_inclusions
import Theorems.hex_26.hex_4a.Thm_IntersubjGPT_remark_outcome_counts

open IntersubjGPT

/-- The set of measurements `M_S(X)` is closed in the product topology on `X → S → ℝ`. -/
private lemma oi_meas_isClosed {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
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
private lemma oi_meas_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    (X : Type*) [Fintype X] : IsCompact (Meas (effects S) 1 X) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : X => Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (oi_meas_isClosed S X) ?_
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro x r
  have hx := hA.1 x
  exact ⟨hx.2.1 r, hx.2.2 r⟩

/-- The complement `1 - a` of an effect is an effect. -/
private lemma oi_one_sub_mem {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E)
    {a : S → ℝ} (ha : a ∈ effects S) : 1 - a ∈ effects S := by
  obtain ⟨haff, ha0, ha1⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro s t r θ h0 h1 hr
    simp only [Pi.sub_apply, Pi.one_apply]
    rw [haff s t r θ h0 h1 hr]
    ring
  · intro r
    have := ha1 r
    simp only [Pi.one_apply, Pi.zero_apply, Pi.sub_apply] at this ⊢
    linarith
  · intro r
    have := ha0 r
    simp only [Pi.one_apply, Pi.zero_apply, Pi.sub_apply] at this ⊢
    linarith

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E) :
    ∀ s₁ s₂ : Sys.S, s₁ ≠ s₂ →
      ∃ (m : ℕ) (A : Fin m → Sys.S → ℝ), A ∈ Meas (effects Sys.S) 1 (Fin m) ∧
        IsCompletelyIntersubjective (effects Sys.S) 1 A ∧ ∃ x, A x s₁ ≠ A x s₂ := by
  intro s₁ s₂ hne
  -- an effect `a` with `a s₁ > a s₂`
  obtain ⟨a₀, ha₀, hdiff⟩ := Sys.separated s₁ s₂ hne
  obtain ⟨a, ha, hlt⟩ : ∃ a ∈ effects Sys.S, a s₂ < a s₁ := by
    rcases lt_or_gt_of_ne hdiff with h | h
    · refine ⟨1 - a₀, oi_one_sub_mem Sys.S ha₀, ?_⟩
      simp only [Pi.sub_apply, Pi.one_apply]
      linarith
    · exact ⟨a₀, ha₀, h⟩
  set K := Meas (effects Sys.S) 1 (Fin 2) with hKdef
  have hK : IsCompact K := oi_meas_isCompact Sys.S (Fin 2)
  -- the two-outcome measurement `(a, 1 - a)`
  have haK : (![a, 1 - a] : Fin 2 → Sys.S → ℝ) ∈ K := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact ha
      · exact oi_one_sub_mem Sys.S ha
    · simp
  -- the continuous linear functional `A ↦ a₀(s₁) - a₀(s₂)`
  let l : (Fin 2 → Sys.S → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sys.S => ℝ) s₁).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Sys.S → ℝ) 0) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sys.S => ℝ) s₂).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Sys.S → ℝ) 0)
  have hl : ∀ B : Fin 2 → Sys.S → ℝ, l B = B 0 s₁ - B 0 s₂ := fun B => rfl
  obtain ⟨z, hzK, hz⟩ := hK.exists_isMaxOn ⟨_, haK⟩ l.continuous.continuousOn
  have hexp : IsExposed ℝ K ({ y ∈ K | ∀ w ∈ K, l w ≤ l y }) := fun _ => ⟨l, rfl⟩
  obtain ⟨A, hA⟩ := (hexp.isCompact hK).extremePoints_nonempty ⟨z, hzK, hz⟩
  have hAext : A ∈ K.extremePoints ℝ := hexp.isExtreme.extremePoints_subset_extremePoints hA
  have hAK : A ∈ K := hA.1.1
  have hAmax := hA.1.2 _ haK
  rw [hl, hl] at hAmax
  have hIS : IsIntersubjective (effects Sys.S) 1 A := (general_inclusions Sys A hAK).2.2 hAext
  have hCIS : IsCompletelyIntersubjective (effects Sys.S) 1 A :=
    ((remark_outcome_counts Sys A hAK).1 (by simp)).mp hIS
  refine ⟨2, A, hAK, hCIS, 0, ?_⟩
  intro h
  have : (![a, 1 - a] : Fin 2 → Sys.S → ℝ) 0 s₁ - (![a, 1 - a] : Fin 2 → Sys.S → ℝ) 0 s₂ ≤ 0 := by
    rw [h, sub_self] at hAmax
    exact hAmax
  simp only [Matrix.cons_val_zero] at this
  linarith
