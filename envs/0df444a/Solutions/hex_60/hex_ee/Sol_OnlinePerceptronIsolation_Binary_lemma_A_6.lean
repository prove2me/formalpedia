-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.lemma_A_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:14:01.46049+00:00
-- url     : https://prove2.me/submissions/1c84b426-4aa1-4b2f-a085-c75ae8328317

import Mathlib
import Definitions.hex_e4.hex_94.Def_OnlinePerceptronIsolation_Binary_RandomizedOnline
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OnlinePerceptronIsolation.Binary

universe u

noncomputable def P1sgnv {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ := fun i => if b i then 1 else -1

theorem P1isIsolated_iff {m n : ℕ} (G : Fin m × Fin n → ℝ) (κ h : ℝ) (σ : Fin n → ℝ) :
    IsIsolated G κ h σ ↔ IsSolution G κ σ ∧ ∀ b : Fin n → Bool,
      ((IsSolution G κ (P1sgnv b) ∧ (hamming σ (P1sgnv b) : ℝ) ≤ h) ↔ P1sgnv b = σ) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun b => h2 _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun τ => ?_⟩
    by_cases hτ : IsSigning τ
    · have e : τ = P1sgnv (fun i => decide (τ i = 1)) := by
        funext i
        rcases hτ i with h | h <;> simp [P1sgnv, h]
      rw [e]; exact h2 _
    · constructor
      · rintro ⟨hs, _⟩; exact absurd hs.1 hτ
      · rintro rfl; exact absurd h1.1 hτ

theorem P1hamming_eq {n : ℕ} (σ τ : Fin n → ℝ) :
    (hamming σ τ : ℝ) = ∑ i, if σ i ≠ τ i then (1 : ℝ) else 0 := by
  classical
  unfold hamming
  rw [Finset.card_filter]
  push_cast
  rfl

theorem P1measurableSet_isIsolated {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (f : α → (Fin m × Fin n → ℝ)) (hf : Measurable f) (g : α → Fin n → ℝ)
    (hg : ∀ i, Measurable fun x => g x i) (κ h : ℝ) :
    MeasurableSet {x | IsIsolated (f x) κ h (g x)} := by
  have hfe : ∀ e : Fin m × Fin n, Measurable fun x => f x e := fun e => (measurable_pi_apply e).comp hf
  have hsol : ∀ σ : α → Fin n → ℝ, (∀ i, Measurable fun x => σ x i) →
      MeasurableSet {x | IsSolution (f x) κ (σ x)} := by
    intro σ hσ
    have h1 : MeasurableSet {x | IsSigning (σ x)} := by
      simp only [IsSigning, Set.setOf_forall]
      refine MeasurableSet.iInter fun i => ?_
      exact (measurableSet_eq_fun (hσ i) measurable_const).union
        (measurableSet_eq_fun (hσ i) measurable_const)
    have h2 : MeasurableSet {x | ∀ j : Fin m, κ * Real.sqrt n ≤ ∑ i : Fin n, f x (j, i) * σ x i} := by
      simp only [Set.setOf_forall]
      refine MeasurableSet.iInter fun j => ?_
      exact measurableSet_le measurable_const
        (Finset.measurable_sum _ fun i _ => (hfe (j, i)).mul (hσ i))
    exact h1.inter h2
  have hham : ∀ τ : Fin n → ℝ, Measurable fun x => (hamming (g x) τ : ℝ) := by
    intro τ
    simp only [P1hamming_eq]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_eq_fun (hg i) measurable_const).compl
  simp only [P1isIsolated_iff, Set.setOf_and, Set.setOf_forall]
  refine (hsol g hg).inter (MeasurableSet.iInter fun b => ?_)
  have hA : MeasurableSet {x | IsSolution (f x) κ (P1sgnv b) ∧ (hamming (g x) (P1sgnv b) : ℝ) ≤ h} :=
    (hsol (fun _ => P1sgnv b) fun i => measurable_const).inter
      (measurableSet_le (hham _) measurable_const)
  have hB : MeasurableSet {x | P1sgnv b = g x} := by
    have : {x | P1sgnv b = g x} = ⋂ i, {x | g x i = P1sgnv b i} := by
      ext x; simp [funext_iff, eq_comm]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hg i) measurable_const
  have : {x | (IsSolution (f x) κ (P1sgnv b) ∧ (hamming (g x) (P1sgnv b) : ℝ) ≤ h) ↔ P1sgnv b = g x}
      = ({x | IsSolution (f x) κ (P1sgnv b) ∧ (hamming (g x) (P1sgnv b) : ℝ) ≤ h} ∩ {x | P1sgnv b = g x}) ∪
        ({x | IsSolution (f x) κ (P1sgnv b) ∧ (hamming (g x) (P1sgnv b) : ℝ) ≤ h}ᶜ ∩ {x | P1sgnv b = g x}ᶜ) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  rw [this]
  exact (hA.inter hB).union (hA.compl.inter hB.compl)

theorem solution (m n : ℕ) (κ h bₙ : ℝ)
    (hbound : ∀ A : Fin n → (Fin m × Fin n → ℝ) → ℝ,
      ABPOnline.IsOnlineAlg m n A → detSuccess A κ h ≤ bₙ) :
    ∀ {Ξ : Type u} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
      (A : Ξ → Fin n → (Fin m × Fin n → ℝ) → ℝ),
      IsRandomizedOnline A → randomSuccess ν A κ h ≤ bₙ := by
  intro Ξ _ ν _ A hA
  haveI : IsProbabilityMeasure (ABPOnline.gaussMat m n) := by
    unfold ABPOnline.gaussMat; infer_instance
  -- bₙ ≥ 0 using the constant algorithm
  have hb0 : 0 ≤ bₙ := by
    have hc : ABPOnline.IsOnlineAlg m n (fun _ _ => 1) := fun k =>
      ⟨fun _ => Or.inl rfl, measurable_const, fun _ _ _ => rfl⟩
    exact le_trans measureReal_nonneg (hbound _ hc)
  have hS : MeasurableSet {p : Ξ × (Fin m × Fin n → ℝ) | IsIsolated p.2 κ h (fun i => A p.1 i p.2)} :=
    P1measurableSet_isIsolated (fun p : Ξ × (Fin m × Fin n → ℝ) => p.2) measurable_snd
      (fun (p : Ξ × (Fin m × Fin n → ℝ)) i => A p.1 i p.2) hA.1 κ h
  unfold randomSuccess
  rw [measureReal_def, Measure.prod_apply hS]
  apply ENNReal.toReal_le_of_le_ofReal hb0
  calc ∫⁻ ξ, ABPOnline.gaussMat m n
          (Prod.mk ξ ⁻¹' {p : Ξ × (Fin m × Fin n → ℝ) | IsIsolated p.2 κ h (fun i => A p.1 i p.2)}) ∂ν
      ≤ ∫⁻ _ξ, ENNReal.ofReal bₙ ∂ν := by
        refine lintegral_mono fun ξ => ?_
        have h1 := hbound (A ξ) (hA.2 ξ)
        unfold detSuccess at h1
        rw [measureReal_def] at h1
        have hfin : ABPOnline.gaussMat m n {G | IsIsolated G κ h (fun i => A ξ i G)} ≠ ⊤ :=
          measure_ne_top _ _
        calc ABPOnline.gaussMat m n
              (Prod.mk ξ ⁻¹' {p : Ξ × (Fin m × Fin n → ℝ) | IsIsolated p.2 κ h (fun i => A p.1 i p.2)})
            = ABPOnline.gaussMat m n {G | IsIsolated G κ h (fun i => A ξ i G)} := rfl
          _ = ENNReal.ofReal ((ABPOnline.gaussMat m n {G | IsIsolated G κ h (fun i => A ξ i G)}).toReal) :=
              (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal bₙ := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal bₙ := by simp
