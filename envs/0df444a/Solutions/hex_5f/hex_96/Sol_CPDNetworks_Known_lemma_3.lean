-- Prove2me | solution 1 for CPDNetworks.Known.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:57:49.056124+00:00
-- url     : https://prove2.me/submissions/e4f523fa-5a0a-450d-b88c-ccf30fe126c2

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_e0.hex_3f.Def_CPDNetworks_Known_Setting

open scoped Matrix
open HighDimProb.RandomMatrices

namespace AuxL3

open CPDNetworks.Lower

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma sum_bern (p : ℝ) : ∑ b : Bool, bern p b = 1 := by
  simp [bern]

lemma sum_weight {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    ∑ y : Obs n T, weight B y = 1 := by
  unfold weight
  have h1 : ∀ t : Fin T, ∑ z : Pair n → Bool, ∏ p : Pair n, bern (B t p.1.1 p.1.2) (z p) = 1 := by
    intro t
    rw [← Fintype.prod_sum (fun (p : Pair n) (b : Bool) => bern (B t p.1.1 p.1.2) b)]
    simp [bern]
  rw [← Fintype.prod_sum (fun (t : Fin T) (z : Pair n → Bool) => ∏ p : Pair n, bern (B t p.1.1 p.1.2) (z p))]
  simp [h1]

lemma weight_nonneg {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (y : Obs n T) : 0 ≤ weight B y := by
  unfold weight
  exact Finset.prod_nonneg fun t _ => Finset.prod_nonneg fun p _ =>
    bern_nonneg (hB t _ _).1 (hB t _ _).2 _

lemma prob_mono {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ t i j, 0 ≤ B t i j ∧ B t i j ≤ 1) (E F : Obs n T → Prop) (h : ∀ y, E y → F y) :
    prob B E ≤ prob B F := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro y _
  by_cases hE : E y
  · rw [if_pos hE, if_pos (h y hE)]
  · rw [if_neg hE]
    split_ifs
    · exact weight_nonneg B hB y
    · exact le_rfl

lemma prob_add_compl {n T : ℕ} (B : Fin T → Matrix (Fin n) (Fin n) ℝ) (E : Obs n T → Prop) :
    prob B E + prob B (fun y => ¬ E y) = 1 := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib, ← sum_weight B]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hE : E y <;> simp [hE]


lemma cardI (T a b : ℕ) (hb : b ≤ T) (P : Fin T → Prop) [DecidablePred P]
    (hP : ∀ s : Fin T, P s ↔ a ≤ (s : ℕ) ∧ (s : ℕ) < b) :
    (Finset.univ.filter P).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter P).map Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hP s).1 hs
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, by omega⟩, (hP _).2 ⟨h1, h2⟩, rfl⟩
  rw [this, Nat.card_Ico]

lemma card_lt (T τ : ℕ) (h : τ ≤ T) :
    (Finset.univ.filter (fun s : Fin T => (s : ℕ) < τ)).card = τ := by
  rw [cardI T 0 τ h _ (fun s => by omega)]; simp

lemma card_ge (T τ : ℕ) (_h : τ ≤ T) :
    (Finset.univ.filter (fun s : Fin T => τ ≤ (s : ℕ))).card = T - τ := by
  rw [cardI T τ T le_rfl _ (fun s => by omega)]

/-- Under a law constant in time the CUSUM equals the noise process. -/
lemma cusum_eq_noise_const {n T : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Obs n T) (τ : ℕ)
    (hτ1 : 1 ≤ τ) (hτT : τ < T) :
    cusum y τ = CPDNetworks.Known.noise (fun _ => M) y τ := by
  unfold cusum CPDNetworks.Known.noise
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    card_lt T τ hτT.le, card_ge T τ hτT.le]
  have h1 : (τ : ℝ) ≠ 0 := by exact_mod_cast (by omega : τ ≠ 0)
  have h2 : ((T : ℝ) - τ) ≠ 0 := by
    have : (τ : ℝ) < T := by exact_mod_cast hτT
    linarith
  rw [smul_sub, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    smul_smul, Nat.cast_sub hτT.le, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  abel

end AuxL3

open AuxL3 in
open CPDNetworks.Lower in
open CPDNetworks.Known in
theorem solution (ε Cε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hC : 0 < Cε)
    (hnoise : IsNoiseConst ε Cε)
    (n T τ : ℕ) (ω α : ℝ) (hn : 1 ≤ n) (hτ1 : 1 ≤ τ) (hτT : τ < T) (hω : 0 ≤ ω)
    (hα0 : 0 < α) (hα1 : α < 1) :
    CPDNetworks.Lower.typeI (n := n) (T := T) ω (testKnown τ (thrKnown ε Cε ω α n)) ≤ α := by
  unfold typeI
  apply Real.sSup_le _ hα0.le
  rintro x ⟨Θ, Pm, hS, rfl⟩
  obtain ⟨⟨⟨hΘs, hΘ01⟩, hΘd⟩, ⟨⟨hPs, hP01⟩, hPd, hPpos⟩, hw⟩ := hS
  set M : Matrix (Fin n) (Fin n) ℝ := Pm ⊙ Θ with hM
  have hM01 : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1 := by
    intro i j
    simp only [hM, Matrix.hadamard_apply]
    exact ⟨mul_nonneg (hP01 i j).1 (hΘ01 i j).1,
      mul_le_one₀ (hP01 i j).2 (hΘ01 i j).1 (hΘ01 i j).2⟩
  have hB01 : ∀ (t : Fin T) i j, 0 ≤ nullParam (T := T) Θ Pm t i j ∧
      nullParam (T := T) Θ Pm t i j ≤ 1 := fun t i j => hM01 i j
  have hB0 : ∀ s : Fin T, IsConnProb0 (nullParam (T := T) Θ Pm s) := by
    intro s
    refine ⟨⟨?_, fun i j => hM01 i j⟩, fun i => ?_⟩
    · show (Pm ⊙ Θ).IsSymm
      ext i j
      simp only [Matrix.transpose_apply, Matrix.hadamard_apply]
      rw [← Matrix.IsSymm.apply hPs, ← Matrix.IsSymm.apply hΘs]
    · show Pm i i * Θ i i = 0
      rw [hΘd i, mul_zero]
  have key := hnoise n T τ (nullParam (T := T) Θ Pm) α hB0 hτ1 hτT hα0 hα1
  -- the deterministic part of the bound equals `2√2(1+ε)√‖M‖_{1,∞}`
  set w := norm1inf M with hwdef
  have hτr : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
  have hτTr : (τ : ℝ) < T := by exact_mod_cast hτT
  have hnp : ∀ s : Fin T, nullParam (T := T) Θ Pm s = M := fun _ => rfl
  have hs1 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => (s : ℕ) < τ),
      norm1inf (nullParam (T := T) Θ Pm s) = τ * w := by
    simp only [hnp]
    rw [Finset.sum_const, card_lt T τ hτT.le, nsmul_eq_mul]
  have hs2 : ∑ s ∈ Finset.univ.filter (fun s : Fin T => τ ≤ (s : ℕ)),
      norm1inf (nullParam (T := T) Θ Pm s) = ((T : ℝ) - τ) * w := by
    simp only [hnp]
    rw [Finset.sum_const, card_ge T τ hτT.le, nsmul_eq_mul, Nat.cast_sub hτT.le]
  have hprod : Real.sqrt (τ * ((T : ℝ) - τ) / T) *
      Real.sqrt (((τ : ℝ)⁻¹) ^ 2 * (τ * w) + (((T : ℝ) - τ)⁻¹) ^ 2 * (((T : ℝ) - τ) * w)) =
      Real.sqrt w := by
    rw [← Real.sqrt_mul (by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
    congr 1
    have h1 : (τ : ℝ) ≠ 0 := by linarith
    have h2 : ((T : ℝ) - τ) ≠ 0 := by linarith
    have h3 : (T : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hbound : 2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (τ * ((T : ℝ) - τ) / T) *
      Real.sqrt (((τ : ℝ)⁻¹) ^ 2 * (τ * w) + (((T : ℝ) - τ)⁻¹) ^ 2 * (((T : ℝ) - τ) * w)) +
        Cε * Real.log (2 * n / α) ≤ thrKnown ε Cε ω α n := by
    unfold thrKnown
    rw [mul_assoc (2 * Real.sqrt 2 * (1 + ε)), hprod]
    have : Real.sqrt w ≤ Real.sqrt ω := Real.sqrt_le_sqrt hw
    have hc : 0 ≤ 2 * Real.sqrt 2 * (1 + ε) := by positivity
    nlinarith
  rw [hs1, hs2] at key
  have hsub : ∀ y : Obs n T, matrixOpNorm (noise (nullParam (T := T) Θ Pm) y τ) ≤
      2 * Real.sqrt 2 * (1 + ε) * Real.sqrt (τ * ((T : ℝ) - τ) / T) *
      Real.sqrt (((τ : ℝ)⁻¹) ^ 2 * (τ * w) + (((T : ℝ) - τ)⁻¹) ^ 2 * (((T : ℝ) - τ) * w)) +
        Cε * Real.log (2 * n / α) → ¬ (testKnown τ (thrKnown ε Cε ω α n) y = true) := by
    intro y hy
    unfold testKnown
    rw [decide_eq_true_iff, not_lt, cusum_eq_noise_const M y τ hτ1 hτT]
    exact hy.trans hbound
  have h1 := prob_mono (nullParam (T := T) Θ Pm) hB01 _ _ hsub
  have h2 := prob_add_compl (nullParam (T := T) Θ Pm)
    (fun y => testKnown τ (thrKnown ε Cε ω α n) y = true)
  linarith
