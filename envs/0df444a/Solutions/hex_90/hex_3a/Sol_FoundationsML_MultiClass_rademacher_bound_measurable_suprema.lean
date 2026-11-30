-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_bound_measurable_suprema
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:41.32154+00:00
-- url     : https://prove2.me/submissions/5f56b907-20b1-4d43-94c8-d08c15437e9b

import Theorems.hex_78.hex_29.Thm_FoundationsML_MultiClass_slot_symmetrization_bound_measurable
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory FoundationsML.MultiClass

theorem solution {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (G : Set (Z → ℝ))
    (hGb : ∀ g ∈ G, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) (hGm : ∀ g ∈ G, Measurable g)
    (m : ℕ) (hm : 0 < m)
    (hΦ : Measurable (fun S : Fin m → Z =>
      sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G)))
    (hghost : Measurable (fun W : (Fin m → Z) × (Fin m → Z) =>
      sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → Z =>
      sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → Z | ∀ g ∈ G, (∫ z, g z ∂D) ≤ (1 / (m : ℝ)) * ∑ i, g (S i) +
        2 * RademacherComplexity D G m + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  classical
  rcases G.eq_empty_or_nonempty with hGe | hGne
  · have : {S : Fin m → Z | ∀ g ∈ G, (∫ z, g z ∂D) ≤ (1 / (m : ℝ)) * ∑ i, g (S i) +
        2 * RademacherComplexity D G m + Real.sqrt (Real.log (1 / δ) / (2 * m))} = Set.univ := by
      ext S; simp [hGe]
    rw [this, measure_univ]; simp; linarith
  let L : (Z → ℝ) → Z → ℝ := fun g z => if g ∈ G then g z else 0
  have hLG : ∀ g ∈ G, ∀ z, L g z = g z := fun g hg z => if_pos hg
  have hLb : ∀ g z, L g z ∈ Set.Icc (0 : ℝ) 1 := by
    intro g z
    by_cases hg : g ∈ G
    · rw [hLG g hg]; exact hGb g hg z
    · simp only [L, hg, if_false]; exact ⟨le_rfl, zero_le_one⟩
  have hLm : ∀ g, Measurable (L g) := by
    intro g
    by_cases hg : g ∈ G
    · have : L g = g := funext (hLG g hg)
      rw [this]; exact hGm g hg
    · have : L g = fun _ => 0 := funext fun z => if_neg hg
      rw [this]; exact measurable_const
  let ℓ : (Z → ℝ) → Fin m ⊕ Fin m → Z → ℝ := fun g _ z => L g z
  let e : (Z → ℝ) → ℝ := fun g => ∫ z, L g z ∂D
  have himg : ∀ (F F' : (Z → ℝ) → ℝ), (∀ g ∈ G, F g = F' g) → F '' G = F' '' G :=
    fun F F' h => Set.image_congr h
  have hdevm : Measurable (fun S : Fin m → Z =>
      sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' G)) := by
    have : (fun S : Fin m → Z =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' G)) =
        (fun S : Fin m → Z =>
          sSup ((fun g : Z → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G)) := by
      funext S; congr 1
      refine himg _ _ fun g hg => ?_
      simp only [e, ℓ, hLG g hg]
    rw [this]; exact hΦ
  have hJ : Measurable (fun W : (Fin m → Z) × (Fin m → Z) =>
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (ℓ p (Sum.inr i) (W.2 i) - ℓ p (Sum.inl i) (W.1 i))) '' G)) := by
    have : (fun W : (Fin m → Z) × (Fin m → Z) =>
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (ℓ p (Sum.inr i) (W.2 i) - ℓ p (Sum.inl i) (W.1 i))) '' G)) =
        (fun W : (Fin m → Z) × (Fin m → Z) =>
          sSup ((fun g : Z → ℝ => (1 / (m : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G)) := by
      funext W; congr 1
      refine himg _ _ fun g hg => ?_
      simp only [ℓ, hLG g hg]
    rw [this]; exact hghost
  have hsideEq : ∀ (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool),
      (fun S : Fin m → Z => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' G)) =
      (fun S : Fin m → Z => sSup ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)) := by
    intro sd σ
    funext S; congr 1
    refine himg _ _ fun g hg => ?_
    simp only [ℓ, hLG g hg]
  have hside : ∀ (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool),
      Measurable (fun S : Fin m → Z => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' G)) := by
    intro sd σ; rw [hsideEq sd σ]; exact hrad σ
  set B : ℝ := RademacherComplexity D G m with hBdef
  have hB : ∀ sd : Fin m → Fin m ⊕ Fin m, ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' G)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B := by
    intro sd
    apply le_of_eq
    rw [hBdef]
    unfold RademacherComplexity EmpiricalRademacherComplexity
    congr 1
    funext S
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact congrFun (hsideEq sd σ) S
  have hprob := slot_symmetrization_bound_measurable D m hm G hGne ℓ e
    (fun p s x => hLb p x) (fun p s => hLm p)
    (fun p hp => ⟨p, hp, fun i => rfl, fun i => le_rfl⟩)
    (fun τ p hp => ⟨p, hp, fun i => ⟨rfl, rfl⟩⟩)
    B (hB Sum.inl) (hB Sum.inr) hdevm hJ (hside Sum.inl) (hside Sum.inr) δ hδ hδ1
  refine hprob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS g hg
  simp only [Set.mem_setOf_eq] at hS
  have hbdd : BddAbove ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' G) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    have he1 : e p ≤ 1 := by
      show ∫ z, L p z ∂D ≤ 1
      calc ∫ z, L p z ∂D ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono (Integrable.of_mem_Icc 0 1 (hLm p).aemeasurable (ae_of_all _ (hLb p)))
              (integrable_const _) fun z => (hLb p z).2
        _ = 1 := by simp
    have hs0 : 0 ≤ (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hLb p _).1)
    linarith
  have hle := le_csSup hbdd ⟨g, hg, rfl⟩
  have he : e g = ∫ z, g z ∂D := by
    show ∫ z, L g z ∂D = _
    exact integral_congr_ae (ae_of_all _ fun z => hLG g hg z)
  have hemp : (1 / (m : ℝ)) * ∑ i, ℓ g (Sum.inl i) (S i) = (1 / (m : ℝ)) * ∑ i, g (S i) := by
    simp only [ℓ, hLG g hg]
  simp only at hle
  rw [he, hemp] at hle
  linarith
