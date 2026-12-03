-- Prove2me | solution 1 for MonteCarloBound.LowerBound.theorem2_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:51.628146+00:00
-- url     : https://prove2.me/submissions/3121f138-c333-4a2c-ba0a-06f5dea5e6a4

import Mathlib
import Definitions.hex_8c.hex_f5.Def_SolutionQuality_SRP_Setting
import Definitions.hex_e3.hex_6c.Def_MonteCarloBound_LowerBound_Setting

open MeasureTheory ProbabilityTheory SolutionQuality.SRP MonteCarloBound.LowerBound

private theorem p2m_loo_pointwise {d : ℕ} {Ξ : Type*}
    (f : E d → Ξ → ℝ) (X : Set (E d)) (hX : X.Nonempty)
    (s : ℕ → Ξ) (n : ℕ) (hn : 1 ≤ n)
    (hbdd : ∀ i ≤ n,
      BddBelow ((fun x => sampleMean f (fun j => s (skipIndex i j)) n x) '' X)) :
    (1 / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), looValue f X s n i ≤
      saaValue f X s (n + 1) := by
  classical
  have hskip (i : ℕ) : Function.Injective (skipIndex i) := by
    intro a b hab
    by_cases ha : a < i <;> by_cases hb : b < i <;>
      simp [skipIndex, ha, hb] at hab <;> omega
  have hsum (i : ℕ) (hi : i ≤ n) (a : ℕ → ℝ) :
      ∑ j ∈ Finset.range n, a (skipIndex i j) =
        (∑ j ∈ Finset.range (n + 1), a j) - a i := by
    calc
      ∑ j ∈ Finset.range n, a (skipIndex i j) =
          ∑ j ∈ (Finset.range (n + 1)).erase i, a j := by
        apply Finset.sum_bij (fun j _ => skipIndex i j)
        · intro j hj
          have hjn : j < n := Finset.mem_range.mp hj
          apply Finset.mem_erase.mpr
          constructor
          · simp only [skipIndex]
            split_ifs <;> omega
          · apply Finset.mem_range.mpr
            simp only [skipIndex]
            split_ifs <;> omega
        · intro a _ b _ hab
          exact hskip i hab
        · intro b hb
          rcases Finset.mem_erase.mp hb with ⟨hbi, hbn⟩
          have hbn' : b < n + 1 := Finset.mem_range.mp hbn
          by_cases hlt : b < i
          · refine ⟨b, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [skipIndex, if_pos hlt]
          · refine ⟨b - 1, Finset.mem_range.mpr (by omega), ?_⟩
            have hnot : ¬b - 1 < i := by omega
            simp only [skipIndex, if_neg hnot]
            omega
        · intro j _
          rfl
      _ = (∑ j ∈ Finset.range (n + 1), a j) - a i :=
        Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have havg (x : E d) :
      (1 / ((n : ℝ) + 1)) *
          ∑ i ∈ Finset.range (n + 1),
            sampleMean f (fun j => s (skipIndex i j)) n x =
        sampleMean f s (n + 1) x := by
    have hsummean :
        (∑ i ∈ Finset.range (n + 1),
          sampleMean f (fun j => s (skipIndex i j)) n x) =
          (1 / (n : ℝ)) *
            (((n : ℝ) + 1) * (∑ j ∈ Finset.range (n + 1), f x (s j)) -
              (∑ j ∈ Finset.range (n + 1), f x (s j))) := by
      calc
        (∑ i ∈ Finset.range (n + 1),
            sampleMean f (fun j => s (skipIndex i j)) n x) =
            ∑ i ∈ Finset.range (n + 1),
              (1 / (n : ℝ)) *
                ((∑ j ∈ Finset.range (n + 1), f x (s j)) - f x (s i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [sampleMean,
            hsum i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (fun j => f x (s j))]
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
    rw [hsummean]
    simp only [sampleMean, Nat.cast_add, Nat.cast_one]
    field_simp [hn0, hn1]
    <;> ring
  apply le_csInf (hX.image (fun x => sampleMean f s (n + 1) x))
  rintro _ ⟨x, hx, rfl⟩
  calc
    (1 / ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n + 1), looValue f X s n i ≤
        (1 / ((n : ℝ) + 1)) *
          ∑ i ∈ Finset.range (n + 1),
            sampleMean f (fun j => s (skipIndex i j)) n x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      exact csInf_le (hbdd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) ⟨x, hx, rfl⟩
    _ = sampleMean f s (n + 1) x := havg x

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (f : E d → Ξ → ℝ) (X : Set (E d))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → Ξ) (hξ : IsIIDSample P μ ξ)
    (n : ℕ) (hn : 1 ≤ n)
    (hmin : ∀ᵐ s ∂(pathLaw P ξ), ∀ m, 1 ≤ m →
      ∃ x ∈ X, ∀ y ∈ X, sampleMean f s m x ≤ sampleMean f s m y)
    (hzint : Integrable (fun ω => saaValue f X (fun i => ξ i ω) n) P)
    (hzint1 : Integrable (fun ω => saaValue f X (fun i => ξ i ω) (n + 1)) P)
    (hzmeas : Measurable (fun s : ℕ → Ξ => saaValue f X s n)) :
    ∫ ω, saaValue f X (fun i => ξ i ω) n ∂P ≤
      ∫ ω, saaValue f X (fun i => ξ i ω) (n + 1) ∂P := by
  classical
  rcases hξ with ⟨hξmeas, hξind, hξlaw⟩
  have hpaths (i : ℕ) : IdentDistrib
      (fun ω j => ξ (skipIndex i j) ω) (fun ω j => ξ j ω) P P := by
    have hskip : Function.Injective (skipIndex i) := by
      intro a b hab
      by_cases ha : a < i <;> by_cases hb : b < i <;>
        simp [skipIndex, ha, hb] at hab <;> omega
    have hdeleted : iIndepFun (fun j => ξ (skipIndex i j)) P :=
      iIndepFun.precomp hskip hξind
    have hdeletedmeas : ∀ j, Measurable (ξ (skipIndex i j)) :=
      fun j => hξmeas (skipIndex i j)
    refine ⟨(measurable_pi_iff.2 hdeletedmeas).aemeasurable,
      (measurable_pi_iff.2 hξmeas).aemeasurable, ?_⟩
    rw [hdeleted.map_fun_eq_infinitePi_map hdeletedmeas,
      hξind.map_fun_eq_infinitePi_map hξmeas]
    simp only [hξlaw]
  have hvalues (i : ℕ) : IdentDistrib
      (fun ω => looValue f X (fun j => ξ j ω) n i)
      (fun ω => saaValue f X (fun j => ξ j ω) n) P P := by
    simpa only [Function.comp_def, looValue] using (hpaths i).comp hzmeas
  have hlooint (i : ℕ) :
      Integrable (fun ω => looValue f X (fun j => ξ j ω) n i) P :=
    (hvalues i).integrable_iff.mpr hzint
  have hlooeq (i : ℕ) :
      ∫ ω, looValue f X (fun j => ξ j ω) n i ∂P =
        ∫ ω, saaValue f X (fun j => ξ j ω) n ∂P :=
    (hvalues i).integral_eq
  simp only [pathLaw] at hmin
  have hmin_full : ∀ᵐ ω ∂P, ∀ m, 1 ≤ m →
      ∃ x ∈ X, ∀ y ∈ X,
        sampleMean f (fun j => ξ j ω) m x ≤
          sampleMean f (fun j => ξ j ω) m y :=
    ae_of_ae_map (measurable_pi_iff.2 hξmeas).aemeasurable hmin
  obtain ⟨ω0, hω0⟩ := hmin_full.exists
  obtain ⟨x0, hx0, _⟩ := hω0 n hn
  have hX : X.Nonempty := ⟨x0, hx0⟩
  have hmin_all : ∀ᵐ ω ∂P, ∀ i : ℕ, ∀ m, 1 ≤ m →
      ∃ x ∈ X, ∀ y ∈ X,
        sampleMean f (fun j => ξ (skipIndex i j) ω) m x ≤
          sampleMean f (fun j => ξ (skipIndex i j) ω) m y := by
    rw [ae_all_iff]
    intro i
    apply ae_of_ae_map
      (p := fun s : ℕ → Ξ => ∀ m, 1 ≤ m →
        ∃ x ∈ X, ∀ y ∈ X, sampleMean f s m x ≤ sampleMean f s m y)
      (hpaths i).aemeasurable_fst
    rw [(hpaths i).map_eq]
    exact hmin
  have hpointwise :
      (fun ω => (1 / ((n : ℝ) + 1)) *
        ∑ i ∈ Finset.range (n + 1), looValue f X (fun j => ξ j ω) n i) ≤ᵐ[P]
      (fun ω => saaValue f X (fun j => ξ j ω) (n + 1)) := by
    filter_upwards [hmin_all] with ω hω
    apply p2m_loo_pointwise f X hX (fun j => ξ j ω) n hn
    intro i hi
    obtain ⟨x, hx, hleast⟩ := hω i n hn
    refine ⟨sampleMean f (fun j => ξ (skipIndex i j) ω) n x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hleast y hy
  have havgint : Integrable
      (fun ω => (1 / ((n : ℝ) + 1)) *
        ∑ i ∈ Finset.range (n + 1), looValue f X (fun j => ξ j ω) n i) P :=
    (integrable_finsetSum (Finset.range (n + 1)) (fun i _ => hlooint i)).const_mul
      (1 / ((n : ℝ) + 1))
  have havg :
      ∫ ω, (1 / ((n : ℝ) + 1)) *
          ∑ i ∈ Finset.range (n + 1), looValue f X (fun j => ξ j ω) n i ∂P =
        ∫ ω, saaValue f X (fun j => ξ j ω) n ∂P := by
    rw [integral_const_mul,
      integral_finsetSum (Finset.range (n + 1)) (fun i _ => hlooint i)]
    simp only [hlooeq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
    <;> ring
  rw [← havg]
  exact integral_mono_ae havgint hzint1 hpointwise
