-- Prove2me | solution 1 for Mata2024.Bridges.rawDyadicRegulatorRegularization
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:01:18.149098+00:00
-- url     : https://prove2.me/submissions/b3f87ac8-077e-49f8-bcc2-210cd508d216

import Theorems.hex_26.hex_7f.Thm_Mata2024_Bridges_rightContinuousDenseMonotoneExtension
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Theorems.hex_f8.hex_3c.Thm_Mata2024_Bridges_rawStrictDyadicEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (A : ℝ≥0→U→ℝ) (hmA : ∀ t, Measurable (A t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let D : Set ℝ≥0 := range (fun z : ℕ×ℕ => d z.1 z.2)
    let G (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
    Measurable G ∧ (∀ u, MonotoneOn (fun t => A t u) D → (∀ t ∈ D, 0 ≤ A t u) →
      Monotone (fun t => G (t,u)) ∧ 0 ≤ G (0,u) ∧
        (∀ t, ContinuousWithinAt (fun s => G (s,u)) (Ici t) t) ∧
        ∀ t, Tendsto (fun n => A (d n (C n t)) u) atTop (𝓝 (G (t,u)))) ∧
    ∀ u t, ContinuousWithinAt (fun s => A s u) (Ici t) t → G (t,u) = A t u := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let E (z : ℕ×ℕ) := d z.1 z.2
  let D : Set ℝ≥0 := range E
  let G (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
  have ht (t : ℝ≥0) : (∀ n, t < d n (C n t)) ∧ Tendsto (fun n => d n (C n t)) atTop (𝓝 t) :=
    (Mata2024.Bridges.strictDyadicApproximants).2 t
  have hD (s t : ℝ≥0) (hst : s<t) : ∃ v ∈ D,s<v ∧ v<t := by
    obtain ⟨n,hn⟩ := ((ht s).2.eventually_lt_const hst).exists
    exact ⟨d n (C n s),⟨(n,C n s),rfl⟩,(ht s).1 n,hn⟩
  refine ⟨Mata2024.Bridges.rawStrictDyadicEvaluation A hmA,?_,?_⟩
  · intro u hm h0
    have H := Mata2024.Bridges.rightContinuousDenseMonotoneExtension D (fun t => A t u) hD hm h0
    have hIn (t : ℝ≥0) (n : ℕ) : d n (C n t) ∈ D ∧ t < d n (C n t) :=
      ⟨⟨(n,C n t),rfl⟩,(ht t).1 n⟩
    have he (t : ℝ≥0) : G (t,u) = sInf ((fun s => A s u) '' (D ∩ Ioi t)) :=
      (H.2.2.2 t (fun n => d n (C n t)) (hIn t) (ht t).2).limUnder_eq
    change Monotone (fun t => G (t,u)) ∧ 0 ≤ G (0,u) ∧
      (∀ t, ContinuousWithinAt (fun s => G (s,u)) (Ici t) t) ∧
        ∀ t, Tendsto (fun n => A (d n (C n t)) u) atTop (𝓝 (G (t,u)))
    refine ⟨?_,?_,?_,?_⟩
    · simp_rw [he]; exact H.1
    · rw [he]; exact H.2.1
    · simp_rw [he]; exact H.2.2.1
    · intro t
      rw [he]
      exact H.2.2.2 t (fun n => d n (C n t)) (hIn t) (ht t).2
  · intro u t hR
    have H : Tendsto (fun n => d n (C n t)) atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨(ht t).2,Eventually.of_forall (fun n => ((ht t).1 n).le)⟩
    exact (hR.tendsto.comp H).limUnder_eq
