-- Prove2me | solution 1 for BartlettBousquetMendelson.LocalRad.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:04:31.429378+00:00
-- url     : https://prove2.me/submissions/b971f23c-b0ac-4f32-9182-f5f15fcc6a4b

import Mathlib
import Definitions.hex_cc.hex_6d.Def_BartlettBousquetMendelson_LocalRad_empMean
import Definitions.hex_60.hex_aa.Def_BartlettBousquetMendelson_LocalRad_weightedClass
import Definitions.hex_1a.hex_f9.Def_BartlettBousquetMendelson_LocalRad_tildeClass

open MeasureTheory BartlettBousquetMendelson.LocalRad

lemma bbm38_weight_bounds {X : Type*} (T : (X → ℝ) → ℝ) (r lam : ℝ) (f : X → ℝ)
    (hr : 0 < r) (hlam : 1 < lam) :
    r ≤ weight T r lam f ∧ weight T r lam f ≤ max r (lam * T f) := by
  unfold weight
  set S := {k : ℕ | T f ≤ r * lam ^ k}
  have hne : S.Nonempty := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (T f / r) hlam
    refine ⟨k, ?_⟩
    show T f ≤ r * lam ^ k
    rw [div_lt_iff₀ hr] at hk
    linarith
  refine ⟨le_mul_of_one_le_right hr.le (one_le_pow₀ hlam.le), ?_⟩
  rcases Nat.eq_zero_or_pos (sInf S) with h0 | hpos
  · rw [h0]; simp
  · have hmem : sInf S - 1 ∉ S := Nat.notMem_of_lt_sInf (by omega)
    have hlt : r * lam ^ (sInf S - 1) < T f := lt_of_not_ge hmem
    have : r * lam ^ sInf S = lam * (r * lam ^ (sInf S - 1)) := by
      conv_lhs => rw [show sInf S = (sInf S - 1) + 1 by omega]
      ring
    rw [this]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left hlt.le (by linarith))

lemma bbm38_core (Pf Pnf T B K r s μ : ℝ) (hB : 0 < B) (hK : 1 < K) (hr : 0 < r) (hμ : 0 < μ)
    (hT0 : 0 ≤ T) (hTB : T ≤ B * Pf) (hrs : r ≤ s) (hs : s ≤ max r (μ * T)) :
    ((r / s) * (Pf - Pnf) ≤ r / (μ * B * K) → Pf ≤ max Pnf (K / (K - 1) * Pnf) + r / (μ * B * K)) ∧
    ((r / s) * (Pnf - Pf) ≤ r / (μ * B * K) → Pnf ≤ (K + 1) / K * Pf + r / (μ * B * K)) := by
  have hs0 : 0 < s := lt_of_lt_of_le hr hrs
  have hPf : 0 ≤ Pf := by nlinarith
  have hc : 0 < r / (μ * B * K) := by positivity
  -- c * s / r ≤ max c (Pf / K)
  have key : r / (μ * B * K) * s / r ≤ max (r / (μ * B * K)) (Pf / K) := by
    rcases le_max_iff.1 hs with h | h
    · refine le_max_of_le_left ?_
      rw [div_le_iff₀ hr]; nlinarith
    · refine le_max_of_le_right ?_
      have e : r / (μ * B * K) * s / r = s / (μ * B * K) := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' : μ * T ≤ μ * (B * Pf) := mul_le_mul_of_nonneg_left hTB hμ.le
      have : s * K ≤ μ * B * Pf * K := by nlinarith
      nlinarith
  have conv : ∀ d, (r / s) * d ≤ r / (μ * B * K) → d ≤ r / (μ * B * K) * s / r := by
    intro d hd
    rw [div_mul_eq_mul_div, div_le_iff₀ hs0] at hd
    rw [le_div_iff₀ hr]; linarith
  constructor
  · intro h
    have h1 := (conv _ h).trans key
    rcases le_max_iff.1 h1 with h2 | h2
    · have := le_max_left Pnf (K / (K - 1) * Pnf); linarith
    · have hK1 : 0 < K - 1 := by linarith
      have h3 : Pf ≤ K / (K - 1) * Pnf := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hK1]
        have : Pf - Pnf ≤ Pf / K := h2
        rw [le_div_iff₀ (by linarith : (0:ℝ) < K)] at this
        nlinarith
      have := le_max_right Pnf (K / (K - 1) * Pnf); linarith
  · intro h
    have h1 := (conv _ h).trans key
    have hK0 : (0:ℝ) < K := by linarith
    have e : (K + 1) / K * Pf = Pf + Pf / K := by field_simp
    have : 0 ≤ Pf / K := by positivity
    rcases le_max_iff.1 h1 with h2 | h2 <;> rw [e] <;> linarith

lemma bbm38_lin {X : Type*} [MeasurableSpace X] (P : Measure X) (n : ℕ) (ω : Fin n → X)
    (a : ℝ) (f : X → ℝ) :
    ∫ y, (a • f) y ∂P = a * ∫ y, f y ∂P ∧ empMean n (a • f) ω = a * empMean n f ω := by
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul]; exact integral_const_mul a _
  · unfold empMean; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

theorem solution {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (F : Set (X → ℝ)) (T : (X → ℝ) → ℝ) (B : ℝ) (n : ℕ) (hn : 0 < n) (ω : Fin n → X)
    (hB : 0 < B) (hT0 : ∀ f ∈ F, 0 ≤ T f) (hTB : ∀ f ∈ F, T f ≤ B * ∫ y, f y ∂P) :
    ∀ K lam r : ℝ, 1 < K → 1 < lam → 0 < r →
      ((∀ g ∈ weightedClass F T r lam, ∫ y, g y ∂P - empMean n g ω ≤ r / (lam * B * K)) →
        ∀ f ∈ F, ∫ y, f y ∂P ≤
          max (empMean n f ω) (K / (K - 1) * empMean n f ω) + r / (lam * B * K)) ∧
      ((∀ g ∈ weightedClass F T r lam, empMean n g ω - ∫ y, g y ∂P ≤ r / (lam * B * K)) →
        ∀ f ∈ F, empMean n f ω ≤ (K + 1) / K * ∫ y, f y ∂P + r / (lam * B * K)) ∧
      ((∀ g ∈ tildeClass F T r, ∫ y, g y ∂P - empMean n g ω ≤ r / (B * K)) →
        ∀ f ∈ F, ∫ y, f y ∂P ≤
          max (empMean n f ω) (K / (K - 1) * empMean n f ω) + r / (B * K)) ∧
      ((∀ g ∈ tildeClass F T r, empMean n g ω - ∫ y, g y ∂P ≤ r / (B * K)) →
        ∀ f ∈ F, empMean n f ω ≤ (K + 1) / K * ∫ y, f y ∂P + r / (B * K)) := by
  intro K lam r hK hlam hr
  have hW : ∀ f ∈ F, _ := fun f hf =>
    let wb := bbm38_weight_bounds T r lam f hr hlam
    bbm38_core (∫ y, f y ∂P) (empMean n f ω) (T f) B K r (weight T r lam f) lam hB hK hr
      (by linarith) (hT0 f hf) (hTB f hf) wb.1 wb.2
  have hTl : ∀ f ∈ F, _ := fun f hf =>
    bbm38_core (∫ y, f y ∂P) (empMean n f ω) (T f) B K r (max (T f) r) 1 hB hK hr one_pos
      (hT0 f hf) (hTB f hf) (le_max_right _ _) (by rw [one_mul, max_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h f hf
    have hg := h _ ⟨f, hf, rfl⟩
    obtain ⟨l1, l2⟩ := bbm38_lin P n ω (r / weight T r lam f) f
    rw [l1, l2] at hg
    exact (hW f hf).1 (by linarith)
  · intro h f hf
    have hg := h _ ⟨f, hf, rfl⟩
    obtain ⟨l1, l2⟩ := bbm38_lin P n ω (r / weight T r lam f) f
    rw [l1, l2] at hg
    exact (hW f hf).2 (by linarith)
  · intro h f hf
    have hg := h _ ⟨f, hf, rfl⟩
    obtain ⟨l1, l2⟩ := bbm38_lin P n ω (r / max (T f) r) f
    rw [l1, l2] at hg
    have := (hTl f hf).1 (by rw [one_mul]; linarith)
    rwa [one_mul] at this
  · intro h f hf
    have hg := h _ ⟨f, hf, rfl⟩
    obtain ⟨l1, l2⟩ := bbm38_lin P n ω (r / max (T f) r) f
    rw [l1, l2] at hg
    have := (hTl f hf).2 (by rw [one_mul]; linarith)
    rwa [one_mul] at this
