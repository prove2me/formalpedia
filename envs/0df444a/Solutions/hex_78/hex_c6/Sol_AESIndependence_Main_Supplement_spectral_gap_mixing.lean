-- Prove2me | solution 1 for AESIndependence.Main.Supplement.spectral_gap_mixing
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:50:17.320883+00:00
-- url     : https://prove2.me/submissions/981d0a95-e01f-42e9-bed2-82c7f605cc38

import Mathlib
import Definitions.hex_9e.hex_d3.Def_AESIndependence_Main_Supplement_MatrixMixing

open AESIndependence.Main
open AESIndependence.Main.Supplement
open Matrix

set_option linter.unusedSectionVars false

namespace P2M_78c689e5

variable {X : Type} [Fintype X] [DecidableEq X]

lemma rayleigh_bdd (K : Matrix X X ℝ) : BddBelow (rayleighValues K) := by
  refine ⟨1 - ∑ x, ∑ y, |K x y|, ?_⟩
  rintro q ⟨f, hf0, hf1, rfl⟩
  have hfx : ∀ x, |f x| ≤ 1 := by
    intro x
    have h : f x ^ 2 ≤ ∑ x, f x ^ 2 :=
      Finset.single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg (f i))
        (Finset.mem_univ x)
    rw [hf1] at h
    exact (sq_le_one_iff_abs_le_one _).1 h
  have key : ∑ x, f x * (∑ y, K x y * f y) ≤ ∑ x, ∑ y, |K x y| := by
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    calc f x * (K x y * f y) ≤ |f x * (K x y * f y)| := le_abs_self _
      _ = |f x| * (|K x y| * |f y|) := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (|K x y| * 1) := by
          apply mul_le_mul (hfx x) (mul_le_mul_of_nonneg_left (hfx y) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = |K x y| := by ring
  have e : ∑ x, f x * (f x - ∑ y, K x y * f y) =
      ∑ x, f x ^ 2 - ∑ x, f x * (∑ y, K x y * f y) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e, hf1]
  linarith

lemma dot_self_nonneg (f : X → ℝ) : 0 ≤ f ⬝ᵥ f :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (f i))

lemma quad_le (K : Matrix X X ℝ) (f : X → ℝ) (hf : ∑ x, f x = 0) :
    f ⬝ᵥ (K *ᵥ f) ≤ lambdaTwo K * (f ⬝ᵥ f) := by
  by_cases h0 : f ⬝ᵥ f = 0
  · have hz : ∀ x, f x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (f i))).1 h0 x
        (Finset.mem_univ x)
      exact mul_self_eq_zero.1 this
    have : f = 0 := funext hz
    subst this
    simp
  · have hpos : 0 < f ⬝ᵥ f := lt_of_le_of_ne (dot_self_nonneg f) (Ne.symm h0)
    obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt (f ⬝ᵥ f) := ⟨_, rfl⟩
    have hs : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 hpos
    have hs2 : s ^ 2 = f ⬝ᵥ f := by rw [hs_def]; exact Real.sq_sqrt hpos.le
    let g : X → ℝ := fun x => f x / s
    have hg0 : ∑ x, g x = 0 := by
      simp only [g, ← Finset.sum_div, hf, zero_div]
    have hg1 : ∑ x, g x ^ 2 = 1 := by
      simp only [g, div_pow, ← Finset.sum_div]
      have : ∑ x, f x ^ 2 = f ⬝ᵥ f := by simp [dotProduct, sq]
      rw [this, ← hs2]
      field_simp
    have hmem : ∑ x, g x * (g x - ∑ y, K x y * g y) ∈ rayleighValues K := ⟨g, hg0, hg1, rfl⟩
    have hle := csInf_le (rayleigh_bdd K) hmem
    have e1 : ∑ x, g x * (g x - ∑ y, K x y * g y) = (f ⬝ᵥ f - f ⬝ᵥ (K *ᵥ f)) / s ^ 2 := by
      have hin : ∀ x, ∑ y, K x y * g y = (∑ y, K x y * f y) / s := by
        intro x
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro y _
        simp only [g]
        ring
      have hterm : ∀ x, g x * (g x - ∑ y, K x y * g y) =
          (f x * f x - f x * (∑ y, K x y * f y)) / s ^ 2 := by
        intro x
        rw [hin x]
        simp only [g]
        field_simp
      rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_div, Finset.sum_sub_distrib]
      rfl
    rw [e1] at hle
    unfold lambdaTwo spectralGap
    have hs2pos : 0 < s ^ 2 := by positivity
    rw [le_div_iff₀ hs2pos, hs2] at hle
    nlinarith

lemma psd_contract (W : Matrix X X ℝ) (hW : W.PosSemidef) (lam : ℝ) (hlam : 0 ≤ lam)
    (f : X → ℝ) (ha : f ⬝ᵥ (W *ᵥ f) ≤ lam * (f ⬝ᵥ f))
    (hc : (W *ᵥ f) ⬝ᵥ (W *ᵥ (W *ᵥ f)) ≤ lam * ((W *ᵥ f) ⬝ᵥ (W *ᵥ f))) :
    (W *ᵥ f) ⬝ᵥ (W *ᵥ f) ≤ lam ^ 2 * (f ⬝ᵥ f) := by
  have hsymm : Wᵀ = W := by
    have := hW.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpsd : ∀ h : X → ℝ, 0 ≤ h ⬝ᵥ (W *ᵥ h) := by
    intro h
    have := hW.dotProduct_mulVec_nonneg h
    simpa using this
  have hsym : ∀ u v : X → ℝ, u ⬝ᵥ (W *ᵥ v) = v ⬝ᵥ (W *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
  have hfg : f ⬝ᵥ (W *ᵥ (W *ᵥ f)) = (W *ᵥ f) ⬝ᵥ (W *ᵥ f) := by rw [hsym]
  have h1 := hpsd (lam • f - W *ᵥ f)
  have h2 := hpsd (f - W *ᵥ f)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at h1 h2
  rw [hfg] at h1 h2
  have hb := dot_self_nonneg (W *ᵥ f)
  have hA := hpsd f
  have hC := hpsd (W *ᵥ f)
  have hF := dot_self_nonneg f
  by_cases hl : lam = 0
  · subst hl
    simp only [zero_mul] at ha hc
    nlinarith
  · have hlpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hl)
    have : lam * ((W *ᵥ f) ⬝ᵥ (W *ᵥ f)) ≤ lam * (lam ^ 2 * (f ⬝ᵥ f)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hlpos

lemma sum_mulVec_of_col (K : Matrix X X ℝ) (hcol : 1 ᵥ* K = 1) (f : X → ℝ) :
    ∑ x, (K *ᵥ f) x = ∑ x, f x := by
  rw [← one_dotProduct, dotProduct_mulVec, hcol, one_dotProduct]

lemma pow_mulVec_one (K : Matrix X X ℝ) (hrow : K *ᵥ 1 = 1) (k : ℕ) : (K ^ k) *ᵥ 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, hrow, ih]

lemma pow_vecMul_one (K : Matrix X X ℝ) (hcol : 1 ᵥ* K = 1) (k : ℕ) : 1 ᵥ* (K ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, hcol]

lemma iter_contract (K : Matrix X X ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hcol : 1 ᵥ* K = 1)
    (hstep : ∀ f : X → ℝ, ∑ x, f x = 0 → (K *ᵥ f) ⬝ᵥ (K *ᵥ f) ≤ ρ * (f ⬝ᵥ f)) :
    ∀ (k : ℕ) (f : X → ℝ), ∑ x, f x = 0 →
      ((K ^ k) *ᵥ f) ⬝ᵥ ((K ^ k) *ᵥ f) ≤ ρ ^ k * (f ⬝ᵥ f) := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f hf
    have hsum : ∑ x, ((K ^ k) *ᵥ f) x = 0 := by
      rw [sum_mulVec_of_col _ (pow_vecMul_one K hcol k), hf]
    rw [pow_succ', ← mulVec_mulVec]
    calc (K *ᵥ (K ^ k *ᵥ f)) ⬝ᵥ (K *ᵥ (K ^ k *ᵥ f))
        ≤ ρ * ((K ^ k *ᵥ f) ⬝ᵥ (K ^ k *ᵥ f)) := hstep _ hsum
      _ ≤ ρ * (ρ ^ k * (f ⬝ᵥ f)) := mul_le_mul_of_nonneg_left (ih f hf) hρ
      _ = ρ ^ (k+1) * (f ⬝ᵥ f) := by ring

lemma ds_nonexp (P : Matrix X X ℝ) (hP : P ∈ doublyStochastic ℝ X) (f : X → ℝ) :
    (P *ᵥ f) ⬝ᵥ (P *ᵥ f) ≤ f ⬝ᵥ f := by
  have hnn : ∀ i j, 0 ≤ P i j := fun i j => nonneg_of_mem_doublyStochastic hP
  have hrow : ∀ i, ∑ j, P i j = 1 := sum_row_of_mem_doublyStochastic hP
  have hcol : ∀ j, ∑ i, P i j = 1 := sum_col_of_mem_doublyStochastic hP
  have hrowle : ∀ i, (P *ᵥ f) i * (P *ᵥ f) i ≤ ∑ j, P i j * (f j * f j) := by
    intro i
    have hm' : (P *ᵥ f) i = ∑ j, P i j * f j := rfl
    have h0 : 0 ≤ ∑ j, P i j * (f j - (P *ᵥ f) i) ^ 2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hnn i j) (sq_nonneg _))
    have hexp : ∑ j, P i j * (f j - (P *ᵥ f) i) ^ 2 = ∑ j, P i j * (f j * f j)
        - 2 * (P *ᵥ f) i * ∑ j, P i j * f j + (P *ᵥ f) i ^ 2 * ∑ j, P i j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexp, ← hm', hrow i] at h0
    nlinarith
  calc (P *ᵥ f) ⬝ᵥ (P *ᵥ f) = ∑ i, (P *ᵥ f) i * (P *ᵥ f) i := rfl
    _ ≤ ∑ i, ∑ j, P i j * (f j * f j) := Finset.sum_le_sum (fun i _ => hrowle i)
    _ = ∑ j, (∑ i, P i j) * (f j * f j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    _ = f ⬝ᵥ f := by simp only [hcol, one_mul]; rfl

lemma tv_nonneg (μ ν : X → ℝ) : 0 ≤ totalVariation μ ν := by
  unfold totalVariation
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

lemma tv_sq_le (K : Matrix X X ℝ) (r : ℕ) (x : X) (hrow : K *ᵥ 1 = 1) (ρ : ℝ)
    (hcontract : ∀ f : X → ℝ, ∑ y, f y = 0 → ((K ^ r) *ᵥ f) ⬝ᵥ ((K ^ r) *ᵥ f) ≤ ρ * (f ⬝ᵥ f))
    (hρ : 0 ≤ ρ) :
    (totalVariation (fun y => (K ^ r) y x) (uniformMass X)) ^ 2 ≤
      (1/4) * (Fintype.card X : ℝ) * ρ := by
  have hNpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card X : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
  have hNc : (Fintype.card X : ℝ) * c = 1 := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  let g : X → ℝ := fun y => (Pi.single x (1:ℝ) : X → ℝ) y - c
  have hg0 : ∑ y, g y = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hNc]; ring
  have hgg : g ⬝ᵥ g ≤ 1 := by
    have hterm : ∀ y, g y * g y = (Pi.single x (1:ℝ) : X → ℝ) y * (1 - 2 * c) + c ^ 2 := by
      intro y
      by_cases hy : y = x
      · subst hy; simp [g]; ring
      · simp [g, hy]; ring
    have : g ⬝ᵥ g = (1 - 2 * c) + (Fintype.card X : ℝ) * c ^ 2 := by
      show ∑ y, g y * g y = _
      rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_pi_single']
      simp
    rw [this]
    nlinarith
  have hpow1 : (K ^ r) *ᵥ 1 = 1 := pow_mulVec_one K hrow r
  have hdiff : ∀ y, (K ^ r) y x - uniformMass X y = ((K ^ r) *ᵥ g) y := by
    intro y
    have hg : g = (Pi.single x (1:ℝ) : X → ℝ) - c • (1 : X → ℝ) := by
      funext z; simp [g]
    rw [hg, mulVec_sub, mulVec_smul, hpow1]
    simp [uniformMass, mulVec_single, hc]
  unfold totalVariation
  simp only [hdiff]
  have hcs : (∑ y, |((K ^ r) *ᵥ g) y|) ^ 2 ≤
      (Fintype.card X : ℝ) * (((K ^ r) *ᵥ g) ⬝ᵥ ((K ^ r) *ᵥ g)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
      (fun y => |((K ^ r) *ᵥ g) y|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at this
    have e : ((K ^ r) *ᵥ g) ⬝ᵥ ((K ^ r) *ᵥ g) = ∑ y, ((K ^ r) *ᵥ g) y ^ 2 := by
      simp [dotProduct, sq]
    rw [e]; exact this
  have hhh : ((K ^ r) *ᵥ g) ⬝ᵥ ((K ^ r) *ᵥ g) ≤ ρ := by
    calc ((K ^ r) *ᵥ g) ⬝ᵥ ((K ^ r) *ᵥ g) ≤ ρ * (g ⬝ᵥ g) := hcontract g hg0
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hgg hρ
      _ = ρ := mul_one ρ
  calc (1 / 2 * ∑ y, |((K ^ r) *ᵥ g) y|) ^ 2 = 1/4 * (∑ y, |((K ^ r) *ᵥ g) y|) ^ 2 := by ring
    _ ≤ 1/4 * ((Fintype.card X : ℝ) * (((K ^ r) *ᵥ g) ⬝ᵥ ((K ^ r) *ᵥ g))) := by gcongr
    _ ≤ 1/4 * ((Fintype.card X : ℝ) * ρ) := by gcongr
    _ = 1/4 * (Fintype.card X : ℝ) * ρ := by ring

lemma rho_bound (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (m : ℕ) (ε : ℝ) (hε0 : 0 < ε) (T : ℕ)
    (hT : ((m : ℝ) + Real.log (1 / ε)) / γ ≤ T) (j : ℕ) (hj : 2 * T ≤ j) :
    (1 - γ) ^ j ≤ Real.exp (-2 * m) * ε ^ 2 := by
  have h1 : 1 - γ ≤ Real.exp (-γ) := by have := Real.add_one_le_exp (-γ); linarith
  have h0 : 0 ≤ 1 - γ := by linarith
  have hγT : (m : ℝ) + Real.log (1 / ε) ≤ γ * T := by rwa [div_le_iff₀ hγ0, mul_comm] at hT
  have hjT : (2 * T : ℝ) ≤ j := by exact_mod_cast hj
  calc (1 - γ) ^ j ≤ Real.exp (-γ) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = Real.exp (-γ * j) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-2 * (m + Real.log (1 / ε))) := by
        apply Real.exp_le_exp.2
        nlinarith
    _ = Real.exp (-2 * m) * ε ^ 2 := by
        rw [show -2 * ((m:ℝ) + Real.log (1 / ε)) = -2 * m + (Real.log ε + Real.log ε) by
              rw [one_div, Real.log_inv]; ring]
        rw [Real.exp_add, Real.exp_add, Real.exp_log hε0]
        ring

lemma final_bound (TV N ρ ε : ℝ) (m : ℕ) (hTV : 0 ≤ TV) (hsq : TV ^ 2 ≤ 1/4 * N * ρ)
    (hN : N ≤ 2 ^ m) (hρ : ρ ≤ Real.exp (-2 * m) * ε ^ 2) (hρ0 : 0 ≤ ρ) (hε : 0 < ε) :
    TV ≤ ε := by
  have h2 : (2:ℝ) ^ m * Real.exp (-2 * m) ≤ 1 := by
    have he : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have : (2:ℝ) ^ m ≤ Real.exp m := by
      calc (2:ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ (by norm_num) he m
        _ = Real.exp m := by rw [← Real.exp_nat_mul]; ring_nf
    calc (2:ℝ) ^ m * Real.exp (-2 * m) ≤ Real.exp m * Real.exp (-2 * m) := by gcongr
      _ = Real.exp (-m) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.2
          have : (0:ℝ) ≤ m := Nat.cast_nonneg m
          linarith
  have : N * ρ ≤ ε ^ 2 := by
    calc N * ρ ≤ 2 ^ m * (Real.exp (-2 * m) * ε ^ 2) := mul_le_mul hN hρ hρ0 (by positivity)
      _ = (2 ^ m * Real.exp (-2 * m)) * ε ^ 2 := by ring
      _ ≤ 1 * ε ^ 2 := by gcongr
      _ = ε ^ 2 := one_mul _
  nlinarith


theorem main_general (hcard : 2 ≤ Fintype.card X) (m : ℕ)
    (hm : (Fintype.card X : ℝ) ≤ 2 ^ m) (W : Matrix X X ℝ)
    (hWcol : W ∈ Matrix.colStochastic ℝ X) (hWpsd : W.PosSemidef) (hlam : lambdaTwo W < 1)
    (ε : ℝ) (hε0 : 0 < ε) (T : ℕ)
    (hT : ((m : ℝ) + Real.log (1 / ε)) / spectralGap W ≤ T) :
    (∀ r : ℕ, T ≤ r → MixedAt W ε r) ∧
    (∀ P : Matrix X X ℝ, P ∈ doublyStochastic ℝ X → W = (P ^ 3).transpose * P ^ 3 →
      ∀ r : ℕ, 6 * T ≤ r → MixedAt P ε r) := by
  have hγ0 : 0 < spectralGap W := by unfold lambdaTwo at hlam; linarith
  have hsymm : Wᵀ = W := by
    have := hWpsd.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hpsd : ∀ h : X → ℝ, 0 ≤ h ⬝ᵥ (W *ᵥ h) := by
    intro h
    have := hWpsd.dotProduct_mulVec_nonneg h
    simpa using this
  have hγ1 : spectralGap W ≤ 1 := by
    obtain ⟨a, b, hab⟩ : ∃ a b : X, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
    obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = Real.sqrt 2 := ⟨_, rfl⟩
    have hs2pos : 0 < s2 := by rw [hs2]; positivity
    have hs2sq : s2 ^ 2 = 2 := by rw [hs2]; exact Real.sq_sqrt (by norm_num)
    let g : X → ℝ := fun x => ((Pi.single a (1:ℝ) : X → ℝ) x - (Pi.single b (1:ℝ) : X → ℝ) x) / s2
    have hg0 : ∑ x, g x = 0 := by
      simp only [g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_pi_single',
        Finset.mem_univ, if_true, sub_self, zero_div]
    have hg1 : ∑ x, g x ^ 2 = 1 := by
      have hterm : ∀ x, g x ^ 2 = ((Pi.single a (1:ℝ) : X → ℝ) x +
          (Pi.single b (1:ℝ) : X → ℝ) x) / 2 := by
        intro x
        simp only [g, div_pow, hs2sq]
        by_cases hxa : x = a
        · subst hxa
          simp [hab]
        · by_cases hxb : x = b
          · subst hxb
            simp [hxa]
          · simp [hxa, hxb]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_pi_single', Finset.sum_pi_single']
      simp
    have hmem : ∑ x, g x * (g x - ∑ y, W x y * g y) ∈ rayleighValues W := ⟨g, hg0, hg1, rfl⟩
    have hle := csInf_le (rayleigh_bdd W) hmem
    have e : ∑ x, g x * (g x - ∑ y, W x y * g y) = ∑ x, g x ^ 2 - g ⬝ᵥ (W *ᵥ g) := by
      have : g ⬝ᵥ (W *ᵥ g) = ∑ x, g x * ∑ y, W x y * g y := rfl
      rw [this, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [e, hg1] at hle
    unfold spectralGap
    linarith [hpsd g]
  have hlam0 : 0 ≤ lambdaTwo W := by unfold lambdaTwo; linarith
  have hlameq : lambdaTwo W = 1 - spectralGap W := rfl
  have hcolW : 1 ᵥ* W = 1 := hWcol.2
  have hrowW : W *ᵥ 1 = 1 := by
    rw [← hsymm, mulVec_transpose]; exact hcolW
  constructor
  · intro r hr x
    have hstep : ∀ f : X → ℝ, ∑ x, f x = 0 →
        (W *ᵥ f) ⬝ᵥ (W *ᵥ f) ≤ (lambdaTwo W) ^ 2 * (f ⬝ᵥ f) := by
      intro f hf
      apply psd_contract W hWpsd _ hlam0 f (quad_le W f hf)
      apply quad_le W (W *ᵥ f)
      rw [sum_mulVec_of_col W hcolW, hf]
    have hit := iter_contract W _ (sq_nonneg _) hcolW hstep r
    have htv := tv_sq_le W r x hrowW _ (fun f hf => hit f hf) (pow_nonneg (sq_nonneg _) r)
    apply final_bound _ _ _ ε m (tv_nonneg _ _) htv hm _ (pow_nonneg (sq_nonneg _) r) hε0
    rw [← pow_mul, hlameq]
    exact rho_bound _ hγ0 hγ1 m ε hε0 T hT (2 * r) (by omega)
  · intro P hP hW r hr x
    have hcolP : 1 ᵥ* P = 1 := (mem_doublyStochastic.1 hP).2.2
    have hrowP : P *ᵥ 1 = 1 := (mem_doublyStochastic.1 hP).2.1
    have hcolP3 : 1 ᵥ* (P ^ 3) = 1 := pow_vecMul_one P hcolP 3
    have hstep3 : ∀ f : X → ℝ, ∑ x, f x = 0 →
        ((P ^ 3) *ᵥ f) ⬝ᵥ ((P ^ 3) *ᵥ f) ≤ lambdaTwo W * (f ⬝ᵥ f) := by
      intro f hf
      have : ((P ^ 3) *ᵥ f) ⬝ᵥ ((P ^ 3) *ᵥ f) = f ⬝ᵥ (W *ᵥ f) := by
        rw [hW, ← mulVec_mulVec, dotProduct_comm f, dotProduct_mulVec, ← mulVec_transpose,
          dotProduct_comm]
      rw [this]
      exact quad_le W f hf
    have hit := iter_contract (P ^ 3) _ hlam0 hcolP3 hstep3 (r / 3)
    have hnonexp : ∀ (j : ℕ) (f : X → ℝ), ((P ^ j) *ᵥ f) ⬝ᵥ ((P ^ j) *ᵥ f) ≤ f ⬝ᵥ f := by
      intro j
      induction j with
      | zero => intro f; simp
      | succ j ih =>
        intro f
        rw [pow_succ', ← mulVec_mulVec]
        exact le_trans (ds_nonexp P hP _) (ih f)
    have hcontract : ∀ f : X → ℝ, ∑ x, f x = 0 →
        ((P ^ r) *ᵥ f) ⬝ᵥ ((P ^ r) *ᵥ f) ≤ (lambdaTwo W) ^ (r / 3) * (f ⬝ᵥ f) := by
      intro f hf
      have hr' : P ^ r = P ^ (r % 3) * (P ^ 3) ^ (r / 3) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hr', ← mulVec_mulVec]
      exact le_trans (hnonexp _ _) (hit f hf)
    have htv := tv_sq_le P r x hrowP _ hcontract (pow_nonneg hlam0 _)
    apply final_bound _ _ _ ε m (tv_nonneg _ _) htv hm _ (pow_nonneg hlam0 _) hε0
    rw [hlameq]
    exact rho_bound _ hγ0 hγ1 m ε hε0 T hT (r / 3) (by omega)

lemma card_le (n t : ℕ) :
    (Fintype.card (DistinctTuple (Fin n → ZMod 2) t) : ℝ) ≤ 2 ^ (n * t) := by
  have h1 : Fintype.card (DistinctTuple (Fin n → ZMod 2) t) ≤
      Fintype.card (Fin t → Fin n → ZMod 2) := Fintype.card_subtype_le _
  have h2 : Fintype.card (Fin t → Fin n → ZMod 2) = 2 ^ (n * t) := by
    simp [ZMod.card, ← pow_mul]
  rw [h2] at h1
  exact_mod_cast h1

end P2M_78c689e5

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n t : ℕ),
      2 ≤ Fintype.card (DistinctTuple (Fin n → ZMod 2) t) →
      ∀ W : Matrix (DistinctTuple (Fin n → ZMod 2) t)
        (DistinctTuple (Fin n → ZMod 2) t) ℝ,
      W ∈ Matrix.colStochastic ℝ (DistinctTuple (Fin n → ZMod 2) t) →
      W.PosSemidef → lambdaTwo W < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let T : ℕ := ⌈C * ((n : ℝ) * (t : ℝ) + Real.log (1 / ε)) /
        spectralGap W⌉₊
      (∀ r : ℕ, T ≤ r → MixedAt W ε r) ∧
      (∀ P : Matrix (DistinctTuple (Fin n → ZMod 2) t)
        (DistinctTuple (Fin n → ZMod 2) t) ℝ,
        P ∈ doublyStochastic ℝ (DistinctTuple (Fin n → ZMod 2) t) →
        W = (P ^ 3).transpose * P ^ 3 →
        ∀ r : ℕ, 6 * T ≤ r → MixedAt P ε r) := by
  refine ⟨1, one_pos, ?_⟩
  intro n t hcard W hWcol hWpsd hlam ε hε0 _
  intro T
  refine P2M_78c689e5.main_general hcard (n * t) (P2M_78c689e5.card_le n t) W hWcol hWpsd hlam
    ε hε0 T ?_
  show _ ≤ ((⌈1 * ((n : ℝ) * (t : ℝ) + Real.log (1 / ε)) / spectralGap W⌉₊ : ℕ) : ℝ)
  have := Nat.le_ceil (1 * ((n : ℝ) * (t : ℝ) + Real.log (1 / ε)) / spectralGap W)
  rw [one_mul] at this ⊢
  push_cast
  exact this
