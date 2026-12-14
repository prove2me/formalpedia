-- Prove2me | solution 1 for AHU.Arith.theorem_8_17
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:55:14.226045+00:00
-- url     : https://prove2.me/submissions/ba522c77-cfea-4b6c-bb3f-e64ef0e06017

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat
import Definitions.hex_25.hex_ca.Def_AHU_Arith_ell
import Definitions.hex_23.hex_ef.Def_AHU_Arith_HGCDCorrected
import Theorems.hex_8e.hex_ff.Thm_AHU_Arith_lemma_8_5

open Polynomial Matrix AHU.Arith

section Helpers

variable {K : Type*} [Field K]

/-! ### Functionality (uniqueness) of `HGCDCorrected` -/

private lemma HGCDCorrected_unique {a₀ a₁ : K[X]} {M₁ M₂ : Matrix (Fin 2) (Fin 2) K[X]}
    (h₁ : HGCDCorrected a₀ a₁ M₁) (h₂ : HGCDCorrected a₀ a₁ M₂) : M₁ = M₂ := by
  induction h₁ generalizing M₂ with
  | line1 hdeg =>
    cases h₂ with
    | line1 _ => rfl
    | line5a hnot _ _ _ => exact absurd hdeg hnot
    | line11 hnot _ _ _ _ => exact absurd hdeg hnot
  | line5a hnot hR hde he ihR =>
    cases h₂ with
    | line1 hdeg => exact absurd hdeg hnot
    | line5a _ hR' _ _ => exact ihR hR'
    | line11 _ hR' hde' he' _ =>
      have hReq := ihR hR'
      subst hReq
      have heq : (![_, _] : Fin 2 → K[X]) = ![_, _] := hde.symm.trans hde'
      have hee : _ = _ := congrFun heq 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hee
      rw [← hee] at he'
      exact absurd he he'
  | line11 hnot hR hde he hS ihR ihS =>
    cases h₂ with
    | line1 hdeg => exact absurd hdeg hnot
    | line5a _ hR' hde' he' =>
      have hReq := ihR hR'
      subst hReq
      have heq : (![_, _] : Fin 2 → K[X]) = ![_, _] := hde.symm.trans hde'
      have hee : _ = _ := congrFun heq 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hee
      rw [← hee] at he'
      exact absurd he' he
    | line11 _ hR' hde' _ hS' =>
      have hReq := ihR hR'
      subst hReq
      have heq : (![_, _] : Fin 2 → K[X]) = ![_, _] := hde.symm.trans hde'
      have hdd : _ = _ := congrFun heq 0
      have hee : _ = _ := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdd hee
      subst hdd; subst hee
      rw [ihS hS']

/-! ### Basic properties of `remSeq` -/

private lemma remSeq_succ_succ_of_ne {R : Type*} [EuclideanDomain R] {a₀ a₁ : R} {i : ℕ}
    (h : remSeq a₀ a₁ (i + 1) ≠ 0) :
    remSeq a₀ a₁ (i + 2) = remSeq a₀ a₁ i % remSeq a₀ a₁ (i + 1) := by
  simp [remSeq, h]

private lemma remSeq_shift {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) (k i : ℕ) :
    remSeq (remSeq a₀ a₁ k) (remSeq a₀ a₁ (k + 1)) i = remSeq a₀ a₁ (k + i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [remSeq]
  | one => simp [remSeq]
  | more i ih0 ih1 =>
    have h1 : k + (i + 1) = (k + i) + 1 := by omega
    have h2 : k + (i + 2) = (k + i) + 2 := by omega
    rw [h2]
    by_cases h0 : remSeq a₀ a₁ (k + i + 1) = 0
    · have h0' : remSeq (remSeq a₀ a₁ k) (remSeq a₀ a₁ (k + 1)) (i + 1) = 0 := by
        rw [ih1, h1, h0]
      simp [remSeq, h0, h0']
    · simp [remSeq, h0, ih0, ih1, h1]

private lemma remSeq_ne_zero_of_succ {R : Type*} [EuclideanDomain R] {a₀ a₁ : R} {i : ℕ}
    (h : remSeq a₀ a₁ (i + 2) ≠ 0) : remSeq a₀ a₁ (i + 1) ≠ 0 := by
  intro h0
  apply h
  simp [remSeq, h0]

private lemma remSeq_ne_zero_of_le {R : Type*} [EuclideanDomain R] {a₀ a₁ : R} {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) (hj : remSeq a₀ a₁ j ≠ 0) : remSeq a₀ a₁ i ≠ 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hj
    · apply ih (by omega)
      cases j with
      | zero => omega
      | succ j' => exact remSeq_ne_zero_of_succ hj

private lemma remSeq_degree_lt_succ {a₀ a₁ : K[X]} (h₁ : a₁.degree < a₀.degree) {i : ℕ}
    (hne : remSeq a₀ a₁ (i + 1) ≠ 0) :
    (remSeq a₀ a₁ (i + 1)).degree < (remSeq a₀ a₁ i).degree := by
  cases i with
  | zero => exact h₁
  | succ j =>
    have hj : remSeq a₀ a₁ (j + 1) ≠ 0 := remSeq_ne_zero_of_succ hne
    rw [remSeq_succ_succ_of_ne hj]
    exact Polynomial.degree_mod_lt _ hj

private lemma remSeq_degree_strictAnti {a₀ a₁ : K[X]} (h₁ : a₁.degree < a₀.degree) {i j : ℕ}
    (hij : i < j) (hj : remSeq a₀ a₁ j ≠ 0) :
    (remSeq a₀ a₁ j).degree < (remSeq a₀ a₁ i).degree := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : (remSeq a₀ a₁ (j + 1)).degree < (remSeq a₀ a₁ j).degree :=
      remSeq_degree_lt_succ h₁ hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact hstep
    · have hjne : remSeq a₀ a₁ j ≠ 0 := by
        cases j with
        | zero => omega
        | succ j' => exact remSeq_ne_zero_of_succ hj
      exact hstep.trans (ih hlt hjne)

private lemma remSeq_eventually_zero_aux (d : ℕ) :
    ∀ a₀ a₁ : K[X], a₁.natDegree ≤ d → ∃ k : ℕ, remSeq a₀ a₁ k = 0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a₀ a₁ hd
    by_cases h1 : a₁ = 0
    · exact ⟨1, by simp [remSeq, h1]⟩
    · by_cases h2 : a₀ % a₁ = 0
      · exact ⟨2, by simp [remSeq, h1, h2]⟩
      · have hdeg : (a₀ % a₁).degree < a₁.degree := Polynomial.degree_mod_lt a₀ h1
        have hnat : (a₀ % a₁).natDegree < a₁.natDegree := by
          rw [Polynomial.degree_eq_natDegree h2, Polynomial.degree_eq_natDegree h1] at hdeg
          exact_mod_cast hdeg
        obtain ⟨k, hk⟩ := ih (a₀ % a₁).natDegree (lt_of_lt_of_le hnat hd) a₁ (a₀ % a₁) le_rfl
        refine ⟨k + 1, ?_⟩
        have hshift := remSeq_shift a₀ a₁ 1 k
        have hseq1 : remSeq a₀ a₁ 1 = a₁ := rfl
        have hseq2 : remSeq a₀ a₁ 2 = a₀ % a₁ := by simp [remSeq, h1]
        rw [hseq1, hseq2, Nat.add_comm] at hshift
        rw [← hshift, hk]

private lemma remSeq_eventually_zero (a₀ a₁ : K[X]) : ∃ k : ℕ, remSeq a₀ a₁ k = 0 :=
  remSeq_eventually_zero_aux a₁.natDegree a₀ a₁ le_rfl

/-! ### Basic properties of `ell` -/

private lemma ell_nonempty (a₀ a₁ : K[X]) (t : ℕ) :
    ({j : ℕ | (remSeq a₀ a₁ (j + 1)).degree ≤ (t : WithBot ℕ)}).Nonempty := by
  obtain ⟨k, hk⟩ := remSeq_eventually_zero a₀ a₁
  cases k with
  | zero =>
    by_cases h1 : a₁ = 0
    · exact ⟨0, by simp [remSeq, h1]⟩
    · refine ⟨1, ?_⟩
      have ha0 : a₀ = 0 := hk
      have hseq2 : remSeq a₀ a₁ 2 = 0 := by simp [remSeq, ha0, h1]
      simp [hseq2]
  | succ j =>
    exact ⟨j, by simp [hk]⟩

private lemma ell_spec (a₀ a₁ : K[X]) (t : ℕ) :
    (remSeq a₀ a₁ (ell a₀ a₁ t + 1)).degree ≤ (t : WithBot ℕ) :=
  Nat.sInf_mem (ell_nonempty a₀ a₁ t)

private lemma ell_lt {a₀ a₁ : K[X]} {t j : ℕ} (hj : j < ell a₀ a₁ t) :
    (t : WithBot ℕ) < (remSeq a₀ a₁ (j + 1)).degree := by
  by_contra hle
  push Not at hle
  exact absurd (Nat.sInf_le hle) (not_le_of_gt hj)

private lemma ell_eq_of {a₀ a₁ : K[X]} {t L : ℕ}
    (hL : (remSeq a₀ a₁ (L + 1)).degree ≤ (t : WithBot ℕ))
    (hlt : ∀ j < L, (t : WithBot ℕ) < (remSeq a₀ a₁ (j + 1)).degree) :
    ell a₀ a₁ t = L := by
  apply le_antisymm
  · exact Nat.sInf_le hL
  · by_contra h
    push Not at h
    exact not_le_of_gt (hlt _ h) (ell_spec a₀ a₁ t)

private lemma ell_eq_zero {a₀ a₁ : K[X]} {t : ℕ} (h : a₁.degree ≤ (t : WithBot ℕ)) :
    ell a₀ a₁ t = 0 :=
  ell_eq_of (by simpa [remSeq] using h) (by intro j hj; omega)

private lemma ell_degree_gt {a₀ a₁ : K[X]} {t : ℕ} (h0 : (t : WithBot ℕ) < a₀.degree) :
    (t : WithBot ℕ) < (remSeq a₀ a₁ (ell a₀ a₁ t)).degree := by
  cases h : ell a₀ a₁ t with
  | zero => simpa [remSeq] using h0
  | succ j =>
    have hj : j < ell a₀ a₁ t := by omega
    exact ell_lt hj

/-! ### Basic properties of `Rmat` -/

private lemma Rmat_self {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) (i : ℕ) :
    Rmat a₀ a₁ i i = 1 := by
  cases i with
  | zero => rfl
  | succ i => simp [Rmat]

private lemma Rmat_succ_of_le {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) {i j : ℕ} (hij : i ≤ j) :
    Rmat a₀ a₁ i (j + 1) =
      elemMat (remSeq a₀ a₁ j / remSeq a₀ a₁ (j + 1)) * Rmat a₀ a₁ i j := by
  conv_lhs => unfold Rmat
  rw [if_neg (by omega)]

private lemma Rmat_mul {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) {i k r : ℕ}
    (hik : i ≤ k) (hkr : k ≤ r) :
    Rmat a₀ a₁ k r * Rmat a₀ a₁ i k = Rmat a₀ a₁ i r := by
  induction r with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Rmat_self]
  | succ r ih =>
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · simp [Rmat_self]
    · have hkr' : k ≤ r := Nat.le_of_lt_succ hlt
      rw [Rmat_succ_of_le a₀ a₁ hkr', Rmat_succ_of_le a₀ a₁ (le_trans hik hkr'),
        Matrix.mul_assoc, ih hkr']

private lemma Rmat_shift {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) (i s : ℕ) :
    Rmat (remSeq a₀ a₁ i) (remSeq a₀ a₁ (i + 1)) 0 s = Rmat a₀ a₁ i (i + s) := by
  induction s with
  | zero => simp [Rmat, Rmat_self]
  | succ s ih =>
    rw [Rmat_succ_of_le _ _ (Nat.zero_le s)]
    have hadd : i + (s + 1) = (i + s) + 1 := by omega
    rw [hadd, Rmat_succ_of_le a₀ a₁ (by omega), ih, remSeq_shift, remSeq_shift]
    rw [hadd]

private lemma elemMat_mulVec {R : Type*} [EuclideanDomain R] (a b : R) :
    elemMat (a / b) *ᵥ ![a, b] = ![b, a % b] := by
  ext idx
  fin_cases idx
  · simp [elemMat, Matrix.mulVec, dotProduct]
  · simp [elemMat, Matrix.mulVec, dotProduct]
    have h := EuclideanDomain.div_add_mod a b
    linear_combination -h

private lemma Rmat_mulVec_zero {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) {j : ℕ}
    (hj : remSeq a₀ a₁ j ≠ 0) :
    Rmat a₀ a₁ 0 j *ᵥ ![a₀, a₁] = ![remSeq a₀ a₁ j, remSeq a₀ a₁ (j + 1)] := by
  cases j with
  | zero =>
    simp [Rmat, remSeq]
  | succ j' =>
    rw [Rmat_succ_of_le a₀ a₁ (Nat.zero_le j'), ← Matrix.mulVec_mulVec]
    have hprev : Rmat a₀ a₁ 0 j' *ᵥ ![a₀, a₁] = ![remSeq a₀ a₁ j', remSeq a₀ a₁ (j' + 1)] := by
      cases j' with
      | zero => simp [Rmat, remSeq]
      | succ j'' =>
        exact (lemma_8_5 a₀ a₁).1 0 (j'' + 1) (Nat.succ_pos j'') hj
    rw [hprev, elemMat_mulVec]
    have hrem : remSeq a₀ a₁ (j' + 2) = remSeq a₀ a₁ j' % remSeq a₀ a₁ (j' + 1) := by
      simp [remSeq, hj]
    rw [hrem]

/-! ### Polynomial degree and division helpers -/

private lemma degree_add_self_le_iff {a₀ p : K[X]} {n : ℕ} (hn : a₀.degree = (n : WithBot ℕ)) :
    p.degree + p.degree ≤ a₀.degree ↔ p.degree ≤ ((n / 2 : ℕ) : WithBot ℕ) := by
  rw [hn]
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.degree_eq_natDegree hp]
    norm_cast
    omega

private lemma poly_div_mod_unique {a b q r : K[X]} (hb : b ≠ 0)
    (heq : a = b * q + r) (hr : r.degree < b.degree) :
    a / b = q ∧ a % b = r := by
  have hdm : b * (a / b) + a % b = a := EuclideanDomain.div_add_mod a b
  have hsub : b * (a / b - q) = r - a % b := by linear_combination hdm + heq
  have hq : a / b = q := by
    by_contra hne
    have hdiff : a / b - q ≠ 0 := sub_ne_zero.mpr hne
    have h1 : b.degree ≤ (b * (a / b - q)).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb,
        Polynomial.degree_eq_natDegree hdiff]
      norm_cast
      omega
    have h2 : (r - a % b).degree < b.degree := by
      calc (r - a % b).degree ≤ max r.degree (a % b).degree := Polynomial.degree_sub_le _ _
        _ < b.degree := max_lt hr (Polynomial.degree_mod_lt a hb)
    rw [hsub] at h1
    exact not_lt_of_ge h1 h2
  refine ⟨hq, ?_⟩
  rw [hq] at hdm
  linear_combination hdm + heq

private lemma degree_div_eq {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hba : b.degree < a.degree) :
    (a / b).degree = ((a.natDegree - b.natDegree : ℕ) : WithBot ℕ) := by
  have hdm : b * (a / b) + a % b = a := EuclideanDomain.div_add_mod a b
  have hmod : (a % b).degree < a.degree := (Polynomial.degree_mod_lt a hb).trans hba
  have hqne : a / b ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hdm
    rw [hdm] at hmod
    exact lt_irrefl _ hmod
  have hmul_deg : (b * (a / b)).degree = a.degree := by
    have hlt : (a % b).degree < (b * (a / b)).degree := by
      calc (a % b).degree < b.degree := Polynomial.degree_mod_lt a hb
        _ ≤ (b * (a / b)).degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb,
            Polynomial.degree_eq_natDegree hqne]
          norm_cast
          omega
    conv_rhs => rw [← hdm]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]
  rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb,
    Polynomial.degree_eq_natDegree hqne, Polynomial.degree_eq_natDegree ha] at hmul_deg
  rw [Polynomial.degree_eq_natDegree hqne]
  norm_cast at hmul_deg ⊢
  omega

private lemma split_X_pow_degree {f f₁ f₂ : K[X]} {k n : ℕ}
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < (k : WithBot ℕ))
    (hn : f.degree = (n : WithBot ℕ)) (hk : k ≤ n) :
    f₁.degree = ((n - k : ℕ) : WithBot ℕ) := by
  have hf₁ : f₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hf
    rw [← hf, hn] at hf₂
    norm_cast at hf₂
    omega
  have hlt : f₂.degree < (f₁ * X ^ k).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf₁]
    calc f₂.degree < (k : WithBot ℕ) := hf₂
      _ ≤ ((f₁.natDegree + k : ℕ) : WithBot ℕ) := by norm_cast; omega
      _ = (f₁.natDegree : WithBot ℕ) + (k : WithBot ℕ) := by norm_cast
  have heq : (f₁ * X ^ k).degree = (n : WithBot ℕ) := by
    rw [← Polynomial.degree_add_eq_left_of_degree_lt hlt, ← hf, hn]
  rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf₁] at heq
  rw [Polynomial.degree_eq_natDegree hf₁]
  norm_cast at heq ⊢
  omega

private lemma split_X_pow_degree_lt {g g₁ g₂ : K[X]} {k n : ℕ}
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < (k : WithBot ℕ))
    (hgn : g.degree < (n : WithBot ℕ)) (hk : k ≤ n) :
    g₁.degree < ((n - k : ℕ) : WithBot ℕ) := by
  by_cases hg₁ : g₁ = 0
  · rw [hg₁, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hlt : g₂.degree < (g₁ * X ^ k).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hg₁]
      calc g₂.degree < (k : WithBot ℕ) := hg₂
        _ ≤ ((g₁.natDegree + k : ℕ) : WithBot ℕ) := by norm_cast; omega
        _ = (g₁.natDegree : WithBot ℕ) + (k : WithBot ℕ) := by norm_cast
    have heq : g.degree = (g₁ * X ^ k).degree := by
      rw [hg, Polynomial.degree_add_eq_left_of_degree_lt hlt]
    rw [heq, Polynomial.degree_mul, Polynomial.degree_X_pow,
      Polynomial.degree_eq_natDegree hg₁] at hgn
    rw [Polynomial.degree_eq_natDegree hg₁]
    norm_cast at hgn ⊢
    omega

private lemma divByMonic_X_pow_spec (p : K[X]) (k : ℕ) :
    p = (p /ₘ X ^ k) * X ^ k + p %ₘ X ^ k ∧ (p %ₘ X ^ k).degree < (k : WithBot ℕ) := by
  have hmon : (X ^ k : K[X]).Monic := Polynomial.monic_X_pow k
  constructor
  · have h := Polynomial.modByMonic_add_div p (X ^ k)
    linear_combination -h
  · have h := Polynomial.degree_modByMonic_lt p hmon
    rwa [Polynomial.degree_X_pow] at h

/-! ### Strengthened (floor-threshold) Lemma 8.7 -/

private lemma lemma_8_7_floor (f f₁ f₂ g g₁ g₂ : K[X]) (k n : ℕ)
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < (k : WithBot ℕ))
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < (k : WithBot ℕ))
    (hn : f.degree = (n : WithBot ℕ)) (hgf : g.degree < f.degree) (hk : k < n) :
    ell f g (k + (n - k) / 2) = ell f₁ g₁ ((n - k) / 2) ∧
      Rmat f g 0 (ell f g (k + (n - k) / 2)) = Rmat f₁ g₁ 0 (ell f₁ g₁ ((n - k) / 2)) := by
  set t := (n - k) / 2 with ht_def
  set L := ell f₁ g₁ t with hL_def
  have hf₁_deg : f₁.degree = ((n - k : ℕ) : WithBot ℕ) :=
    split_X_pow_degree hf hf₂ hn (le_of_lt hk)
  have hg₁_deg : g₁.degree < f₁.degree := by
    rw [hf₁_deg]
    exact split_X_pow_degree_lt hg hg₂ (by rwa [← hn]) (le_of_lt hk)
  have hnt : n - (t + 1) ≤ k + t := by omega
  -- Main invariant up to L
  have hinv : ∀ j ≤ L,
      remSeq f₁ g₁ j ≠ 0 ∧ (t : WithBot ℕ) < (remSeq f₁ g₁ j).degree ∧
      (∃ U V : K[X],
        remSeq f g j = remSeq f₁ g₁ j * X ^ k + U ∧
        U.degree < ((n - (remSeq f₁ g₁ j).natDegree : ℕ) : WithBot ℕ) ∧
        remSeq f g (j + 1) = remSeq f₁ g₁ (j + 1) * X ^ k + V ∧
        V.degree < ((n - (remSeq f₁ g₁ j).natDegree : ℕ) : WithBot ℕ)) ∧
      (∀ i < j,
        ((k + t : ℕ) : WithBot ℕ) < (remSeq f g (i + 1)).degree ∧
        remSeq f g i / remSeq f g (i + 1) = remSeq f₁ g₁ i / remSeq f₁ g₁ (i + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hf₁_ne : f₁ ≠ 0 := by
        intro h0; rw [h0, Polynomial.degree_zero] at hf₁_deg; exact WithBot.bot_ne_coe hf₁_deg
      have hf₁_nat : f₁.natDegree = n - k := by
        rw [Polynomial.degree_eq_natDegree hf₁_ne] at hf₁_deg
        exact_mod_cast hf₁_deg
      have hnk : n - (n - k) = k := by omega
      refine ⟨hf₁_ne, ?_, ⟨f₂, g₂, ?_, ?_, ?_, ?_⟩, ?_⟩
      · change (t : WithBot ℕ) < f₁.degree
        rw [hf₁_deg]; norm_cast; omega
      · simpa [remSeq] using hf
      · simpa [remSeq, hf₁_nat, hnk] using hf₂
      · simpa [remSeq] using hg
      · simpa [remSeq, hf₁_nat, hnk] using hg₂
      · intro i hi; omega
    | succ j ih =>
      intro hjL
      obtain ⟨hHj_ne, hHj_gt, ⟨U, V, hAj, hU, hAj1, hV⟩, hprev⟩ := ih (Nat.le_of_succ_le hjL)
      have hj_lt_L : j < L := Nat.lt_of_succ_le hjL
      have hHj1_gt : (t : WithBot ℕ) < (remSeq f₁ g₁ (j + 1)).degree := ell_lt hj_lt_L
      have hHj1_ne : remSeq f₁ g₁ (j + 1) ≠ 0 := by
        intro h0; rw [h0, Polynomial.degree_zero] at hHj1_gt; exact not_lt_bot hHj1_gt
      have hHj1_lt_Hj : (remSeq f₁ g₁ (j + 1)).degree < (remSeq f₁ g₁ j).degree :=
        remSeq_degree_lt_succ hg₁_deg hHj1_ne
      set d := (remSeq f₁ g₁ j).natDegree with hd_def
      set b := (remSeq f₁ g₁ (j + 1)).natDegree with hb_def
      have hd_eq : (remSeq f₁ g₁ j).degree = (d : WithBot ℕ) :=
        Polynomial.degree_eq_natDegree hHj_ne
      have hb_eq : (remSeq f₁ g₁ (j + 1)).degree = (b : WithBot ℕ) :=
        Polynomial.degree_eq_natDegree hHj1_ne
      have hbd : b < d := by
        rw [hb_eq, hd_eq] at hHj1_lt_Hj; exact_mod_cast hHj1_lt_Hj
      have htb : t < b := by
        rw [hb_eq] at hHj1_gt; exact_mod_cast hHj1_gt
      have hd_le : d ≤ n - k := by
        cases j with
        | zero =>
          change f₁.natDegree ≤ n - k
          have hf₁_ne : f₁ ≠ 0 := hHj_ne
          rw [Polynomial.degree_eq_natDegree hf₁_ne] at hf₁_deg
          have : f₁.natDegree = n - k := by exact_mod_cast hf₁_deg
          omega
        | succ j' =>
          have hlt0 : (remSeq f₁ g₁ (j' + 1)).degree < (remSeq f₁ g₁ 0).degree :=
            remSeq_degree_strictAnti hg₁_deg (Nat.succ_pos j') hHj_ne
          rw [hd_eq] at hlt0
          change (d : WithBot ℕ) < f₁.degree at hlt0
          rw [hf₁_deg] at hlt0
          have : d < n - k := by exact_mod_cast hlt0
          omega
      -- Degree of A_{j+1} = H_{j+1} * X^k + V is b + k
      have hV_lt_bk : V.degree < (remSeq f₁ g₁ (j + 1) * X ^ k).degree := by
        rw [Polynomial.degree_mul, hb_eq, Polynomial.degree_X_pow]
        calc V.degree < ((n - d : ℕ) : WithBot ℕ) := hV
          _ ≤ ((b + k : ℕ) : WithBot ℕ) := by norm_cast; omega
          _ = (b : WithBot ℕ) + (k : WithBot ℕ) := by norm_cast
      have hAj1_deg : (remSeq f g (j + 1)).degree = ((b + k : ℕ) : WithBot ℕ) := by
        rw [hAj1, Polynomial.degree_add_eq_left_of_degree_lt hV_lt_bk,
          Polynomial.degree_mul, hb_eq, Polynomial.degree_X_pow]
        norm_cast
      have hAj1_ne : remSeq f g (j + 1) ≠ 0 := by
        intro h0; rw [h0, Polynomial.degree_zero] at hAj1_deg; exact WithBot.bot_ne_coe hAj1_deg
      -- Division identity: q = H_j / H_{j+1}, r = H_j % H_{j+1} = H_{j+2}
      set q := remSeq f₁ g₁ j / remSeq f₁ g₁ (j + 1)
      set r := remSeq f₁ g₁ j % remSeq f₁ g₁ (j + 1)
      have hHr : remSeq f₁ g₁ (j + 2) = r := by simp [remSeq, hHj1_ne, r]
      have hq_deg : q.degree = ((d - b : ℕ) : WithBot ℕ) :=
        degree_div_eq hHj_ne hHj1_ne hHj1_lt_Hj
      set W := U - q * V
      have hW_deg : W.degree < ((n - b : ℕ) : WithBot ℕ) := by
        have hU_lt : U.degree < ((n - b : ℕ) : WithBot ℕ) :=
          lt_of_lt_of_le hU (by norm_cast; omega)
        have hqV_lt : (q * V).degree < ((n - b : ℕ) : WithBot ℕ) := by
          by_cases hV0 : V = 0
          · simp [hV0]
          · rw [Polynomial.degree_mul, hq_deg, Polynomial.degree_eq_natDegree hV0]
            rw [Polynomial.degree_eq_natDegree hV0] at hV
            have hVn : V.natDegree < n - d := by exact_mod_cast hV
            norm_cast
            omega
        exact lt_of_le_of_lt (Polynomial.degree_sub_le U (q * V)) (max_lt hU_lt hqV_lt)
      have hrem_deg : (r * X ^ k + W).degree < (remSeq f g (j + 1)).degree := by
        rw [hAj1_deg]
        have hr_lt : (r * X ^ k).degree < ((b + k : ℕ) : WithBot ℕ) := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hrdeg : r.degree < (b : WithBot ℕ) := by
              rw [← hb_eq]; exact Polynomial.degree_mod_lt _ hHj1_ne
            rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hr0]
            rw [Polynomial.degree_eq_natDegree hr0] at hrdeg
            have hrn : r.natDegree < b := by exact_mod_cast hrdeg
            norm_cast
            omega
        have hW_lt : W.degree < ((b + k : ℕ) : WithBot ℕ) :=
          lt_of_lt_of_le hW_deg (by norm_cast; omega)
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hr_lt hW_lt)
      have hdiv_eq : remSeq f g j = remSeq f g (j + 1) * q + (r * X ^ k + W) := by
        have hdm : remSeq f₁ g₁ (j + 1) * q + r = remSeq f₁ g₁ j :=
          EuclideanDomain.div_add_mod _ _
        rw [hAj, hAj1]
        dsimp only [W]
        linear_combination (X ^ k) * (-hdm)
      have ⟨hquot, hmod⟩ := poly_div_mod_unique hAj1_ne hdiv_eq hrem_deg
      have hAj2 : remSeq f g (j + 2) = remSeq f₁ g₁ (j + 2) * X ^ k + W := by
        have : remSeq f g (j + 2) = remSeq f g j % remSeq f g (j + 1) := by
          simp [remSeq, hAj1_ne]
        rw [this, hmod, hHr]
      have hV_lt_nb : V.degree < ((n - b : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hV (by norm_cast; omega)
      refine ⟨hHj1_ne, hHj1_gt, ⟨V, W, hAj1, hV_lt_nb, hAj2, hW_deg⟩, ?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hprev i hlt
      · refine ⟨?_, hquot⟩
        rw [hAj1_deg]; norm_cast; omega
  -- Apply invariant at j = L
  obtain ⟨hHL_ne, hHL_gt, ⟨U, V, _, _, hAL1, hV⟩, hquot_all⟩ := hinv L le_rfl
  -- Show (remSeq f g (L + 1)).degree ≤ k + t
  have hHL1_le : (remSeq f₁ g₁ (L + 1)).degree ≤ (t : WithBot ℕ) := ell_spec f₁ g₁ t
  have hdL : t < (remSeq f₁ g₁ L).natDegree := by
    rw [Polynomial.degree_eq_natDegree hHL_ne] at hHL_gt
    exact_mod_cast hHL_gt
  have hAL1_le : (remSeq f g (L + 1)).degree ≤ ((k + t : ℕ) : WithBot ℕ) := by
    rw [hAL1]
    have h1 : (remSeq f₁ g₁ (L + 1) * X ^ k).degree ≤ ((k + t : ℕ) : WithBot ℕ) := by
      by_cases h0 : remSeq f₁ g₁ (L + 1) = 0
      · simp [h0]
      · rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree h0]
        rw [Polynomial.degree_eq_natDegree h0] at hHL1_le
        have : (remSeq f₁ g₁ (L + 1)).natDegree ≤ t := by exact_mod_cast hHL1_le
        norm_cast
        omega
    have h2 : V.degree ≤ ((k + t : ℕ) : WithBot ℕ) :=
      le_of_lt (lt_of_lt_of_le hV (by norm_cast; omega))
    exact le_trans (Polynomial.degree_add_le _ _) (max_le h1 h2)
  have hell_eq : ell f g (k + t) = L :=
    ell_eq_of hAL1_le (fun i hi => (hquot_all i hi).1)
  refine ⟨hell_eq, ?_⟩
  rw [hell_eq]
  -- Equal quotients up to L imply equal Rmat 0 L
  have hRmat_eq : ∀ j ≤ L, Rmat f g 0 j = Rmat f₁ g₁ 0 j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hjL
      rw [Rmat_succ_of_le f g (Nat.zero_le j), Rmat_succ_of_le f₁ g₁ (Nat.zero_le j),
        ih (Nat.le_of_succ_le hjL), (hquot_all j (Nat.lt_of_succ_le hjL)).2]
  exact hRmat_eq L le_rfl

/-! ### Main existence proof by strong induction on `n` -/

private lemma HGCDCorrected_exists (n : ℕ) :
    ∀ a₀ a₁ : K[X], a₀.degree = (n : WithBot ℕ) → a₁.degree < (n : WithBot ℕ) → 0 < n →
      HGCDCorrected a₀ a₁ (Rmat a₀ a₁ 0 (ell a₀ a₁ (n / 2))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a₀ a₁ hn h₁ hn₀
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0; rw [h0, Polynomial.degree_zero] at hn; exact WithBot.bot_ne_coe hn
    have ha₀_nat : a₀.natDegree = n := by
      rw [Polynomial.degree_eq_natDegree ha₀_ne] at hn
      exact_mod_cast hn
    by_cases hbase : a₁.degree + a₁.degree ≤ a₀.degree
    · -- Case 1: line 1 (early return I)
      have ha₁_le : a₁.degree ≤ ((n / 2 : ℕ) : WithBot ℕ) :=
        (degree_add_self_le_iff hn).mp hbase
      rw [ell_eq_zero ha₁_le]
      exact HGCDCorrected.line1 hbase
    · -- Enter the else branch: n / 2 < deg(a₁) < n, so n ≥ 3
      have ha₁_gt : ((n / 2 : ℕ) : WithBot ℕ) < a₁.degree := by
        by_contra hle; push Not at hle
        exact hbase ((degree_add_self_le_iff hn).mpr hle)
      have ha₁_ne : a₁ ≠ 0 := by
        intro h0; rw [h0, Polynomial.degree_zero] at ha₁_gt; exact not_lt_bot ha₁_gt
      have hn_ge3 : 3 ≤ n := by
        rw [Polynomial.degree_eq_natDegree ha₁_ne] at ha₁_gt h₁
        have hgt' : n / 2 < a₁.natDegree := by exact_mod_cast ha₁_gt
        have hlt' : a₁.natDegree < n := by exact_mod_cast h₁
        omega
      set m := n / 2 with hm_def
      have hm_eq : a₀.natDegree / 2 = m := by rw [ha₀_nat]
      have hm_lt_n : m < n := by omega
      have hnm_pos : 0 < n - m := by omega
      have hnm_lt : n - m < n := by omega
      -- Split a₀ and a₁ at X^m
      set b₀ := a₀ /ₘ X ^ m
      set b₁ := a₁ /ₘ X ^ m
      obtain ⟨ha₀_split, hc₀_deg⟩ := divByMonic_X_pow_spec a₀ m
      obtain ⟨ha₁_split, hc₁_deg⟩ := divByMonic_X_pow_spec a₁ m
      have hb₀_deg : b₀.degree = ((n - m : ℕ) : WithBot ℕ) :=
        split_X_pow_degree ha₀_split hc₀_deg hn (le_of_lt hm_lt_n)
      have hb₁_deg : b₁.degree < ((n - m : ℕ) : WithBot ℕ) :=
        split_X_pow_degree_lt ha₁_split hc₁_deg h₁ (le_of_lt hm_lt_n)
      -- First recursive call: HGCDCorrected b₀ b₁ R
      have hR_raw := ih (n - m) hnm_lt b₀ b₁ hb₀_deg hb₁_deg hnm_pos
      have ⟨hell1, hR_eq⟩ := lemma_8_7_floor a₀ b₀ (a₀ %ₘ X ^ m) a₁ b₁ (a₁ %ₘ X ^ m) m n
        ha₀_split hc₀_deg ha₁_split hc₁_deg hn (by rwa [hn]) hm_lt_n
      set t₁ := (n - m) / 2
      set j := ell a₀ a₁ (m + t₁)
      set R := Rmat a₀ a₁ 0 j
      have hR : HGCDCorrected (a₀ /ₘ X ^ (a₀.natDegree / 2)) (a₁ /ₘ X ^ (a₀.natDegree / 2)) R := by
        rw [hm_eq]
        change HGCDCorrected b₀ b₁ R
        rw [show R = Rmat b₀ b₁ 0 (ell b₀ b₁ ((n - m) / 2)) from hR_eq]
        exact hR_raw
      -- Compute [d; e] = R *ᵥ ![a₀, a₁] = ![A_j, A_{j+1}]
      have hAj_gt : ((m + t₁ : ℕ) : WithBot ℕ) < (remSeq a₀ a₁ j).degree := by
        apply ell_degree_gt
        rw [hn]; norm_cast; omega
      have hAj_ne : remSeq a₀ a₁ j ≠ 0 := by
        intro h0; rw [h0, Polynomial.degree_zero] at hAj_gt; exact not_lt_bot hAj_gt
      have hde : R *ᵥ ![a₀, a₁] = ![remSeq a₀ a₁ j, remSeq a₀ a₁ (j + 1)] :=
        Rmat_mulVec_zero a₀ a₁ hAj_ne
      set d := remSeq a₀ a₁ j
      set e := remSeq a₀ a₁ (j + 1)
      have he_le_mt1 : e.degree ≤ ((m + t₁ : ℕ) : WithBot ℕ) := ell_spec a₀ a₁ (m + t₁)
      by_cases he : e.degree + e.degree ≤ a₀.degree
      · -- Case 2: line 5a (early return R)
        have he_le_m : e.degree ≤ (m : WithBot ℕ) := (degree_add_self_le_iff hn).mp he
        have hj_eq : ell a₀ a₁ m = j := by
          apply ell_eq_of he_le_m
          intro i hi
          have hAi1_gt : ((m + t₁ : ℕ) : WithBot ℕ) < (remSeq a₀ a₁ (i + 1)).degree :=
            ell_lt hi
          exact lt_of_le_of_lt (by norm_cast; omega) hAi1_gt
        rw [hj_eq]
        exact HGCDCorrected.line5a hbase hR hde he
      · -- Case 3: lines 6–11
        have he_gt_m : (m : WithBot ℕ) < e.degree := by
          by_contra hle; push Not at hle
          exact he ((degree_add_self_le_iff hn).mpr hle)
        have he_ne : e ≠ 0 := by
          intro h0; rw [h0, Polynomial.degree_zero] at he_gt_m; exact not_lt_bot he_gt_m
        set p := e.natDegree with hp_def
        have he_deg : e.degree = (p : WithBot ℕ) := Polynomial.degree_eq_natDegree he_ne
        have hp_gt_m : m < p := by
          rw [he_deg] at he_gt_m; exact_mod_cast he_gt_m
        have hp_le_mt1 : p ≤ m + t₁ := by
          rw [he_deg] at he_le_mt1; exact_mod_cast he_le_mt1
        set k' := 2 * m - p with hk'_def
        have hk'_eq : 2 * (a₀.natDegree / 2) - e.natDegree = k' := by rw [hm_eq]
        have hk'_lt_p : k' < p := by omega
        have hpk'_pos : 0 < p - k' := by omega
        have hpk'_lt_n : p - k' < n := by omega
        have hpk'_half : k' + (p - k') / 2 = m := by omega
        -- f = d % e = remSeq a₀ a₁ (j + 2)
        set f := d % e
        have hf_seq : f = remSeq a₀ a₁ (j + 2) := by simp [remSeq, d, e, he_ne, f]
        have hf_lt_e : f.degree < (p : WithBot ℕ) := by
          rw [← he_deg]; exact Polynomial.degree_mod_lt d he_ne
        -- Split e and f at X^k'
        set g₀ := e /ₘ X ^ k'
        set g₁ := f /ₘ X ^ k'
        obtain ⟨he_split, hh₀_deg⟩ := divByMonic_X_pow_spec e k'
        obtain ⟨hf_split, hh₁_deg⟩ := divByMonic_X_pow_spec f k'
        have hg₀_deg : g₀.degree = ((p - k' : ℕ) : WithBot ℕ) :=
          split_X_pow_degree he_split hh₀_deg he_deg (le_of_lt hk'_lt_p)
        have hg₁_deg : g₁.degree < ((p - k' : ℕ) : WithBot ℕ) :=
          split_X_pow_degree_lt hf_split hh₁_deg hf_lt_e (le_of_lt hk'_lt_p)
        -- Second recursive call: HGCDCorrected g₀ g₁ S
        have hS_raw := ih (p - k') hpk'_lt_n g₀ g₁ hg₀_deg hg₁_deg hpk'_pos
        have ⟨_, hS_eq⟩ := lemma_8_7_floor e g₀ (e %ₘ X ^ k') f g₁ (f %ₘ X ^ k') k' p
          he_split hh₀_deg hf_split hh₁_deg he_deg (by rwa [he_deg]) hk'_lt_p
        rw [hpk'_half] at hS_eq
        set L₂ := ell e f m
        set S := Rmat e f 0 L₂
        have hS : HGCDCorrected (e /ₘ X ^ (2 * (a₀.natDegree / 2) - e.natDegree))
            ((d % e) /ₘ X ^ (2 * (a₀.natDegree / 2) - e.natDegree)) S := by
          rw [hk'_eq]
          change HGCDCorrected g₀ g₁ S
          rw [show S = Rmat g₀ g₁ 0 (ell g₀ g₁ ((p - k') / 2)) from hS_eq]
          exact hS_raw
        -- Relate ell a₀ a₁ m to j + 1 + L₂
        have hell_m : ell a₀ a₁ m = j + 1 + L₂ := by
          apply ell_eq_of
          · have hshift := remSeq_shift a₀ a₁ (j + 1) (L₂ + 1)
            have hadd : j + 1 + (L₂ + 1) = j + 1 + L₂ + 1 := by omega
            rw [← hadd, ← hshift]
            have h1 : remSeq a₀ a₁ (j + 1) = e := rfl
            have h2 : remSeq a₀ a₁ (j + 1 + 1) = f := hf_seq.symm
            rw [h1, h2]
            exact ell_spec e f m
          · intro i hi
            by_cases hij : i < j
            · have hgt := ell_lt (a₀ := a₀) (a₁ := a₁) (t := m + t₁) hij
              exact lt_of_le_of_lt (by norm_cast; omega) hgt
            · by_cases hijeq : i = j
              · subst hijeq; exact he_gt_m
              · have hs_lt : i - (j + 1) < L₂ := by omega
                have hgt := ell_lt (a₀ := e) (a₁ := f) (t := m) hs_lt
                have hshift := remSeq_shift a₀ a₁ (j + 1) (i - (j + 1) + 1)
                have h1 : remSeq a₀ a₁ (j + 1) = e := rfl
                have h2 : remSeq a₀ a₁ (j + 1 + 1) = f := hf_seq.symm
                have hidx : j + 1 + (i - (j + 1) + 1) = i + 1 := by omega
                rw [h1, h2, hidx] at hshift
                rwa [← hshift]
        -- Combine matrices: S * elemMat (d / e) * R = Rmat a₀ a₁ 0 (j + 1 + L₂)
        have hmat : S * elemMat (d / e) * R = Rmat a₀ a₁ 0 (ell a₀ a₁ m) := by
          rw [hell_m, Matrix.mul_assoc]
          have hstep : elemMat (d / e) * R = Rmat a₀ a₁ 0 (j + 1) := by
            rw [Rmat_succ_of_le a₀ a₁ (Nat.zero_le j)]
          have hS_shift : S = Rmat a₀ a₁ (j + 1) (j + 1 + L₂) := by
            have h := Rmat_shift a₀ a₁ (j + 1) L₂
            have h1 : remSeq a₀ a₁ (j + 1) = e := rfl
            have h2 : remSeq a₀ a₁ (j + 1 + 1) = f := hf_seq.symm
            rw [h1, h2] at h
            exact h
          rw [hstep, hS_shift, Rmat_mul a₀ a₁ (Nat.zero_le (j + 1)) (Nat.le_add_right _ _)]
        rw [← hmat]
        exact HGCDCorrected.line11 hbase hR hde he hS

end Helpers

theorem solution {K : Type*} [Field K] (a₀ a₁ : K[X]) (n : ℕ)
    (hn : a₀.degree = n) (h₁ : a₁.degree < n) (hn₀ : 0 < n) :
    HGCDCorrected a₀ a₁ (Rmat a₀ a₁ 0 (ell a₀ a₁ (n / 2))) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) K[X], HGCDCorrected a₀ a₁ M →
        M = Rmat a₀ a₁ 0 (ell a₀ a₁ (n / 2)) := by
  have hex := HGCDCorrected_exists n a₀ a₁ hn h₁ hn₀
  exact ⟨hex, fun M hM => HGCDCorrected_unique hM hex⟩
