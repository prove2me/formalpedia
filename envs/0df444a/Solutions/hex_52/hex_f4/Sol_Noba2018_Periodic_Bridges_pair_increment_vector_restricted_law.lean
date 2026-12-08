-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.pair_increment_vector_restricted_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:50:41.007791+00:00
-- url     : https://prove2.me/submissions/63808454-e204-4339-bbdc-31e7ab249600

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Theorems.hex_78.hex_5b.Thm_Noba2018_Periodic_Bridges_pairIncrementStationary
import Theorems.hex_56.hex_8e.Thm_Noba2018_Periodic_Bridges_filteredIncrementVectorProduct
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (r : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ w n t, T n w ≤ t ↔ n < count T t w)
    (s : ℝ≥0) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) (n : ℕ) :
    (P.restrict A).map (fun w (i : Fin n) =>
      (L.X (s+t (i+1)) w-L.X (s+t i) w,count T (s+t (i+1)) w-count T (s+t i) w)) =
    P A • P.map (fun w (i : Fin n) =>
      (L.X (t (i+1)) w-L.X (t i) w,count T (t (i+1)) w-count T (t i) w)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let F (u : ℝ≥0) : Filtration ℕ mΩ :=
    ⟨fun i => 𝓕 (u+t i), (fun i j hij => 𝓕.mono (add_le_add_right (ht hij) _)), fun _ => 𝓕.le _⟩
  let Y (u : ℝ≥0) (i : ℕ) (w : Ω) : ℝ × ℕ :=
    (L.X (u+t (i+1)) w-L.X (u+t i) w,count T (u+t (i+1)) w-count T (u+t i) w)
  have ht' (i : ℕ) : t i ≤ t (i+1) := ht (Nat.le_succ i)
  have hm (u : ℝ≥0) (i : ℕ) : Measurable[F u (i+1)] (Y u i) := by
    have H := 𝓕.mono (add_le_add_right (ht' i) u)
    exact ((L.adapted _).sub ((L.adapted _).mono H le_rfl)).prodMk
      ((hT.2.2.2.2.1 _).sub ((hT.2.2.2.2.1 _).mono H le_rfl))
  have hi (u : ℝ≥0) (i : ℕ) : Indep (MeasurableSpace.comap (Y u i) inferInstance) (F u i) P :=
    hT.2.2.2.2.2.2 _ _ (add_le_add_right (ht' i) u)
  have HA : MeasurableSet[F s 0] A := 𝓕.mono (le_add_of_nonneg_right (by simp : (0:ℝ≥0) ≤ t 0)) _ hA
  have law₁ := Noba2018.Periodic.Bridges.filteredIncrementVectorProduct (F s) (Y s) (hm s) (hi s) A HA n
  have law₂ := Noba2018.Periodic.Bridges.filteredIncrementVectorProduct
    (F 0) (Y 0) (hm 0) (hi 0) univ (@MeasurableSet.univ Ω (F 0 0)) n
  rw [Measure.restrict_univ,measure_univ,one_smul] at law₂
  have hh (i : Fin n) : P.map (Y s i) = P.map (Y 0 i) := by
    have H₁ := Noba2018.Periodic.Bridges.pairIncrementStationary L r T hT hCount
      (s+t i) (s+t (i+1)) (add_le_add_right (ht' i) s)
    have H₂ := Noba2018.Periodic.Bridges.pairIncrementStationary L r T hT hCount
      (t i) (t (i+1)) (ht' i)
    simp only [add_tsub_add_eq_tsub_left] at H₁
    exact H₁.trans (by simpa only [Y,zero_add] using H₂.symm)
  rw [show (fun i : Fin n => P.map (Y s i)) = (fun i : Fin n => P.map (Y 0 i)) from funext hh,
    ← law₂] at law₁
  simpa only [Y,zero_add] using law₁
