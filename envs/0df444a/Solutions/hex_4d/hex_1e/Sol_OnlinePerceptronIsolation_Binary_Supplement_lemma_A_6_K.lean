-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.Supplement.lemma_A_6_K
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:29.07319+00:00
-- url     : https://prove2.me/submissions/d5e73515-6f9c-409e-b118-97206b46e597

import Mathlib
import Definitions.hex_cf.hex_18.Def_OnlinePerceptronIsolation_Binary_Supplement_RandomSuccessK

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OnlinePerceptronIsolation.Binary OnlinePerceptronIsolation.Binary.Supplement

universe u

theorem solution (m n : ℕ) (K : Set ℝ) (h bₙ : ℝ)
    (hbound : ∀ A : Fin n → (Fin m × Fin n → ℝ) → ℝ,
      ABPOnline.IsOnlineAlg m n A → detSuccessK A K h ≤ bₙ) :
    ∀ {Ξ : Type u} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
      (A : Ξ → Fin n → (Fin m × Fin n → ℝ) → ℝ),
      IsRandomizedOnline A → randomSuccessK ν A K h ≤ bₙ := by
  classical
  intro Ξ _ ν _ A hA
  let μ := ABPOnline.gaussMat m n
  let _ : IsProbabilityMeasure μ := by
    unfold μ ABPOnline.gaussMat
    infer_instance
  let f := fun (p : Ξ × (Fin m × Fin n → ℝ)) (i : Fin n) => A p.1 i p.2
  have hf : Measurable f := measurable_pi_lambda f hA.1
  let σ := fun (s : Fin n → Bool) (i : Fin n) => if s i then (1 : ℝ) else -1
  let E := fun s => {G | IsIsolatedK (m := m) G K h (σ s)}
  let D := fun s => {p | f p = σ s}
  have hD : ∀ s, MeasurableSet (D s) :=
    fun s => hf (measurableSet_singleton (σ s))
  -- K need not be measurable. Take a Gaussian measurable hull for each signing.
  let T := ⋃ s, Prod.snd ⁻¹' toMeasurable μ (E s) ∩ D s
  have hT : MeasurableSet T := MeasurableSet.iUnion fun s =>
    (measurable_snd (measurableSet_toMeasurable μ (E s))).inter (hD s)
  have hsub : {p | IsIsolatedK p.2 K h (f p)} ⊆ T := by
    intro p hp
    change IsIsolatedK p.2 K h (f p) at hp
    let s := fun i => decide (f p i = 1)
    have heq : f p = σ s := by
      funext i
      rcases hp.1.1 i with hi | hi <;> simp [σ, s, hi]
    refine Set.mem_iUnion.mpr ⟨s, subset_toMeasurable μ (E s) ?_, heq⟩
    change IsIsolatedK p.2 K h (σ s)
    rwa [← heq]
  have hb : 0 ≤ bₙ := by
    obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure ν
    exact ENNReal.toReal_nonneg.trans (hbound (A ξ) (hA.2 ξ))
  apply ENNReal.toReal_le_of_le_ofReal hb
  refine (measure_mono (μ := ν.prod μ) hsub).trans ?_
  rw [Measure.prod_apply hT]
  calc
    _ ≤ ∫⁻ _ : Ξ, ENNReal.ofReal bₙ ∂ν := by
      apply lintegral_mono
      intro ξ
      let B := fun s => Prod.mk ξ ⁻¹' D s
      have hB : ∀ s, MeasurableSet (B s) := fun s => measurable_prodMk_left (hD s)
      have heq : μ (⋃ s, E s ∩ B s) = μ (⋃ s, toMeasurable μ (E s) ∩ B s) :=
        measure_iUnion_congr_of_subset
          (fun s => Set.inter_subset_inter_left _ (subset_toMeasurable μ (E s)))
          (fun s => (Measure.measure_toMeasurable_inter (hB s) (measure_ne_top μ (E s))).le)
      change μ (Prod.mk ξ ⁻¹' T) ≤ ENNReal.ofReal bₙ
      unfold T
      rw [Set.preimage_iUnion]
      change μ (⋃ s, toMeasurable μ (E s) ∩ B s) ≤ ENNReal.ofReal bₙ
      rw [← heq, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hb]
      refine le_trans (measureReal_mono (μ := μ) ?_) (hbound (A ξ) (hA.2 ξ))
      intro G hG
      obtain ⟨s, hs, he⟩ := Set.mem_iUnion.mp hG
      change f (ξ, G) = σ s at he
      change IsIsolatedK G K h (f (ξ, G))
      rw [he]
      exact hs
    _ = ENNReal.ofReal bₙ := by simp
