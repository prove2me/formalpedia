-- Prove2me | solution 1 for EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:36:47.435026+00:00
-- url     : https://prove2.me/submissions/8ce4228c-fddc-4a8c-bb19-4fc2b2b309b2

import Theorems.hex_eb.hex_97.Thm_EthierKurtz_tid_solution_continuous_modification
import Theorems.hex_a6.hex_ec.Thm_EthierKurtz_time_inhomogeneous_diffusion_one_dim_unique_continuous

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz.OneDimAux

variable {d : ℕ}

/-- A measurable modification with continuous paths of a solution is again a solution. -/
lemma solves_of_modification {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) [IsFiniteMeasure P]
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    (hYc : ∀ w, Continuous (fun t => Y t w)) (hYm : ∀ t, Measurable (Y t))
    (hYX : ∀ t, Y t =ᵐ[P] X t) :
    SolvesTimeInhomogeneousDiffusion a b μ P Y := by
  obtain ⟨hXm, hX0, hmart⟩ := hX
  have hYjoint : Measurable (fun z : ℝ≥0 × Ω => Y z.1 z.2) :=
    measurable_uncurry_of_continuous_of_measurable hYc hYm
  refine ⟨hYjoint, ?_, ?_⟩
  · rw [Measure.map_congr (hYX 0)]; exact hX0
  · intro f hf hfc s t hst n r hr h
    -- for a.e. `w`, the paths agree for a.e. time
    have hset : MeasurableSet {p : Ω × ℝ | Y p.2.toNNReal p.1 = X p.2.toNNReal p.1} := by
      have h1 : Measurable (fun p : Ω × ℝ => Y p.2.toNNReal p.1) :=
        hYjoint.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
      have h2 : Measurable (fun p : Ω × ℝ => X p.2.toNNReal p.1) :=
        hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
      exact measurableSet_eq_fun h1 h2
    have hae : ∀ᵐ w ∂P, ∀ᵐ u ∂(volume : Measure ℝ), Y u.toNNReal w = X u.toNNReal w := by
      rw [Measure.ae_ae_comm hset]
      exact ae_of_all _ fun u => hYX u.toNNReal
    have hfin : ∀ᵐ w ∂P, (∀ i, Y (r i) w = X (r i) w) ∧ Y s w = X s w ∧ Y t w = X t w := by
      have hr' : ∀ᵐ w ∂P, ∀ i, Y (r i) w = X (r i) w := ae_all_iff.mpr fun i => hYX (r i)
      filter_upwards [hr', hYX s, hYX t] with w h1 h2 h3 using ⟨h1, h2, h3⟩
    rw [← hmart f hf hfc s t hst n r hr h]
    apply integral_congr_ae
    filter_upwards [hae, hfin] with w hw ⟨h1, h2, h3⟩
    have hint : (∫ u in (s : ℝ)..(t : ℝ),
          diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
            (Y u.toNNReal w)) =
        ∫ u in (s : ℝ)..(t : ℝ),
          diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
            (X u.toNNReal w) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hw] with u hu _
      rw [hu]
    simp only [hint, h1, h2, h3]

end EthierKurtz.OneDimAux

open EthierKurtz.OneDimAux in
theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (helliptic : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, t ≤ T →
        ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 →
          ε ≤ inner ℝ θ (a (t, x) θ))
    (hspatial : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ < δ →
          ∀ t : ℝ≥0, t ≤ T → ‖a (t, y) - a (t, x)‖ < ε)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by
  intro Ω m P hP X hX Ω' m' Q hQ Y hY t
  obtain ⟨X', hX'c, hX'm, hX'X⟩ := EthierKurtz.tid_solution_continuous_modification d a b ha hb
    hnonneg hlocal hgrowth μ Ω m P hP X hX
  obtain ⟨Y', hY'c, hY'm, hY'Y⟩ := EthierKurtz.tid_solution_continuous_modification d a b ha hb
    hnonneg hlocal hgrowth μ Ω' m' Q hQ Y hY
  have hX' := solves_of_modification a b μ P X X' hX hX'c hX'm hX'X
  have hY' := solves_of_modification a b μ Q Y Y' hY hY'c hY'm hY'Y
  have key := EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique_continuous d a b ha hb
    hsym hnonneg hlocal helliptic hspatial hgrowth μ Ω m P hP X' hX'c hX' Ω' m' Q hQ Y' hY'c hY' t
  rw [← Measure.map_congr (hX'X t), ← Measure.map_congr (hY'Y t)]
  exact key
