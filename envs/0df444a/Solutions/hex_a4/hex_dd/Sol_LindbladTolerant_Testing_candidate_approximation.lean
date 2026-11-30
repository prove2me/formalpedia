-- Prove2me | solution 1 for LindbladTolerant.Testing.candidate_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:28.581895+00:00
-- url     : https://prove2.me/submissions/8d48c733-99ea-4659-9808-10b5e4fc8de0

import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_d3.hex_2e.Def_LindbladTolerant_Testing_measurement_model
import Definitions.hex_b1.hex_c5.Def_LindbladTolerant_Testing_estimator
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block
set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ComplexConjugate
noncomputable section
namespace LindbladTolerant.Testing.E41
open LindbladTolerant.Testing LindbladTolerant.Testing.PL
variable {n : ℕ}
def restr (R : Finset (Fin n)) (q : Pauli n) : Pauli n := fun i => if i ∈ R then q i else 0
def starP (P q : Pauli n) : Pauli n := fun i => mulLabel (q i) (P i)
def phaseP (P q : Pauli n) : ℂ := ∏ i, mulPhase (q i) (P i)
lemma mulLabel_zero_right (a : Fin 4) : mulLabel a 0 = a := by revert a; decide
lemma mulLabel_zero_left (b : Fin 4) : mulLabel 0 b = b := by revert b; decide
lemma mulLabel_invol (a b : Fin 4) : mulLabel (mulLabel a b) b = a := by revert a b; decide
lemma mulLabel_eq_zero_iff (a b : Fin 4) : mulLabel a b = 0 ↔ a = b := by revert a b; decide
lemma mulPhase_zero_right (a : Fin 4) : mulPhase a 0 = 1 := by simp [mulPhase]
lemma norm_mulPhase (a b : Fin 4) : ‖mulPhase a b‖ = 1 := by
  unfold mulPhase; split_ifs <;> simp
lemma mem_support {p : Pauli n} {i : Fin n} : i ∈ support p ↔ p i ≠ 0 := by
  simp [support]
lemma starP_starP (P q : Pauli n) : starP P (starP P q) = q := by
  funext i; simp [starP, mulLabel_invol]
lemma starP_injective (P : Pauli n) : Function.Injective (starP P) := by
  intro a b h; rw [← starP_starP P a, h, starP_starP]
lemma restr_starP (P q : Pauli n) :
    restr (support P) (starP P q) = starP P (restr (support P) q) := by
  funext i
  by_cases hi : i ∈ support P
  · simp [restr, starP, hi]
  · have : P i = 0 := by simpa [mem_support] using hi
    simp [restr, starP, hi, this, mulLabel_zero_right]
lemma phaseP_restr (P q : Pauli n) : phaseP P q = phaseP P (restr (support P) q) := by
  unfold phaseP
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ support P
  · simp [restr, hi]
  · have : P i = 0 := by simpa [mem_support] using hi
    simp [this, mulPhase_zero_right]
lemma norm_phaseP (P q : Pauli n) : ‖phaseP P q‖ = 1 := by
  simp [phaseP, norm_mulPhase]
lemma support_restr (R : Finset (Fin n)) (q : Pauli n) : support (restr R q) ⊆ R := by
  intro i hi
  rw [mem_support] at hi
  by_contra h; exact hi (by simp [restr, h])
lemma restr_restr (R : Finset (Fin n)) (Q : Pauli n) (h : support Q ⊆ R) : restr R Q = Q := by
  funext i
  by_cases hi : i ∈ R
  · simp [restr, hi]
  · have : Q i = 0 := by
      by_contra hc; exact hi (h (mem_support.2 hc))
    simp [restr, hi, this]
lemma support_starP_subset (P Q : Pauli n) (h : support Q ⊆ support P) :
    support (starP P Q) ⊆ support P := by
  intro i hi
  have := support_mulLabel_subset Q P hi
  rcases Finset.mem_union.1 this with h1 | h1
  · exact h h1
  · exact h1
lemma cover (P Q qi qj : Pauli n) (hi : restr (support P) qi = Q)
    (hj : restr (support P) qj = starP P Q) : support P ⊆ support qi ∪ support qj := by
  intro l hl
  rw [Finset.mem_union, mem_support, mem_support]
  by_contra hc
  push Not at hc
  have h1 : Q l = 0 := by rw [← hi]; simp [restr, hl, hc.1]
  have h2 : starP P Q l = 0 := by rw [← hj]; simp [restr, hl, hc.2]
  simp only [starP, h1, mulLabel_zero_left] at h2
  exact (mem_support.1 hl) h2
lemma vanish (P : Pauli n) (S : Finset (Fin n)) (c : Pauli n → ℂ)
    (hloc : ∀ q, c q ≠ 0 → support q ⊆ S) (hPS : ¬ support P ⊆ S) (q : Pauli n) :
    c q * conj (c (starP P q)) = 0 := by
  by_contra hne
  have h1 : c q ≠ 0 := left_ne_zero_of_mul hne
  have h2 : c (starP P q) ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  obtain ⟨i, hiP, hiS⟩ := Finset.not_subset.1 hPS
  have hq : q i = 0 := by
    by_contra h; exact hiS (hloc q h1 (mem_support.2 h))
  have : starP P q i ≠ 0 := by simpa [starP, hq, mulLabel_zero_left] using mem_support.1 hiP
  exact hiS (hloc _ h2 (mem_support.2 this))
end LindbladTolerant.Testing.E41
namespace LindbladTolerant.Testing.E41
open LindbladTolerant.Testing LindbladTolerant.Testing.PL
variable {n : ℕ} {A : Type} [Fintype A] (c : A → Pauli n → ℂ) (S : A → Finset (Fin n))
def RS (P : Pauli n) : Finset (Pauli n) := Finset.univ.filter (fun Q => support Q ⊆ support P)
def Dq (P Q : Pauli n) : ℝ :=
  ∑ a, ∑ q, if (support P ⊆ S a ∧ restr (support P) q = Q) then Complex.normSq (c a q) else 0
def Bq (P Q : Pauli n) : ℂ :=
  ∑ a, ∑ q, if restr (support P) q = Q then c a q * conj (c a (starP P q)) else 0
def Wt (P : Pauli n) : ℝ :=
  ∑ a, if support P ⊆ S a then ∑ q, Complex.normSq (c a q) else 0
lemma sum_fiber (P : Pauli n) {M : Type} [AddCommMonoid M] (f : Pauli n → M) :
    ∑ q, f q = ∑ Q ∈ RS P, ∑ q, if restr (support P) q = Q then f q else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_ite_eq]
  simp [RS, support_restr]
lemma Z_decomp (P : Pauli n) :
    ∑ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q =
      ∑ Q ∈ RS P, phaseP P Q * Bq c P Q := by
  have h1 : ∀ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q =
      ∑ Q ∈ RS P, phaseP P Q *
        ∑ q, if restr (support P) q = Q then c a q * conj (c a (starP P q)) else 0 := by
    intro a
    rw [sum_fiber P]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rw [phaseP_restr P q, h]; ring
    · simp
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [Bq, Finset.mul_sum]
lemma norm_Z_le (P : Pauli n) :
    ‖∑ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q‖ ≤
      ∑ Q ∈ RS P, ‖Bq c P Q‖ := by
  rw [Z_decomp]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [norm_mul, norm_phaseP, one_mul]
lemma Dq_nonneg (P Q : Pauli n) : 0 ≤ Dq c S P Q := by
  unfold Dq
  refine Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun q _ => ?_))
  split_ifs <;> simp [Complex.normSq_nonneg]
lemma Bq_sq_le (P Q : Pauli n) (hloc : ∀ a q, c a q ≠ 0 → support q ⊆ S a) :
    ‖Bq c P Q‖ ^ 2 ≤ Dq c S P Q * Dq c S P (starP P Q) := by
  classical
  set x : A × Pauli n → ℂ := fun z =>
    if (support P ⊆ S z.1 ∧ restr (support P) z.2 = Q) then c z.1 z.2 else 0 with hx
  set y : A × Pauli n → ℂ := fun z =>
    if (support P ⊆ S z.1 ∧ restr (support P) z.2 = Q) then conj (c z.1 (starP P z.2)) else 0
    with hy
  have hB : Bq c P Q = ∑ z, x z * y z := by
    rw [Bq, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [hx, hy]
    by_cases h1 : restr (support P) q = Q
    · by_cases h2 : support P ⊆ S a
      · simp [h1, h2]
      · simp [h1, h2, vanish P (S a) (c a) (hloc a) h2 q]
    · simp [h1]
  have hX : ∑ z, ‖x z‖ ^ 2 = Dq c S P Q := by
    rw [Dq, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [hx]
    split_ifs <;> simp [Complex.sq_norm]
  have hY : ∑ z, ‖y z‖ ^ 2 = Dq c S P (starP P Q) := by
    rw [Dq, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hinv : Function.Involutive (starP P) := starP_starP P
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [hy, Function.Involutive.coe_toPerm, starP_starP]
    have hiff : restr (support P) (starP P q) = Q ↔ restr (support P) q = starP P Q := by
      rw [restr_starP]
      constructor
      · intro h; rw [← h, starP_starP]
      · intro h; rw [h, starP_starP]
    by_cases h : support P ⊆ S a ∧ restr (support P) (starP P q) = Q
    · have h' : support P ⊆ S a ∧ restr (support P) q = starP P Q := ⟨h.1, hiff.1 h.2⟩
      rw [if_pos h, if_pos h', Complex.norm_conj, Complex.sq_norm]
    · have h' : ¬ (support P ⊆ S a ∧ restr (support P) q = starP P Q) :=
        fun h'' => h ⟨h''.1, hiff.2 h''.2⟩
      rw [if_neg h, if_neg h']; simp
  have h1 : ‖Bq c P Q‖ ≤ ∑ z, ‖x z‖ * ‖y z‖ := by
    rw [hB]; refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖x z‖) (fun z => ‖y z‖)
  rw [hX, hY] at h2
  calc ‖Bq c P Q‖ ^ 2 ≤ (∑ z, ‖x z‖ * ‖y z‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
lemma sum_Dq (P : Pauli n) : ∑ Q ∈ RS P, Dq c S P Q = Wt c S P := by
  unfold Dq Wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with hS
  · rw [sum_fiber P (fun q => Complex.normSq (c a q))]
    refine Finset.sum_congr rfl (fun Q _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp [hS]
  · simp [hS]
lemma Dq_le_Wt (P Q : Pauli n) (hQ : Q ∈ RS P) : Dq c S P Q ≤ Wt c S P := by
  rw [← sum_Dq]
  exact Finset.single_le_sum (fun Q _ => Dq_nonneg c S P Q) hQ
lemma Dq_le_fiber (P Q : Pauli n) :
    Dq c S P Q ≤ ∑ q, if restr (support P) q = Q then ∑ a, Complex.normSq (c a q) else 0 := by
  unfold Dq
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun q _ => ?_)
  split_ifs with h
  · refine Finset.sum_le_sum (fun a _ => ?_)
    split_ifs <;> simp [Complex.normSq_nonneg]
  · simp [h]
lemma Wt_eq_zero (P : Pauli n) (k : ℕ) (hS : ∀ a, (S a).card ≤ k) (hk : k < (support P).card) :
    Wt c S P = 0 := by
  unfold Wt
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [if_neg]
  intro h
  have := Finset.card_le_card h
  have := hS a
  omega
end LindbladTolerant.Testing.E41
namespace LindbladTolerant.Testing.E41
open LindbladTolerant.Testing LindbladTolerant.Testing.PL
lemma xexp_le (x : ℝ) (m : ℕ) (hm : 1 ≤ m) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x) ^ m ≤ 1 / (Real.exp 1 * m) := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (1 - x) ^ m ≤ Real.exp (-((m:ℝ) * x)) := by
    have : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    calc (1 - x)^m ≤ (Real.exp (-x))^m := pow_le_pow_left₀ (by linarith) this m
      _ = Real.exp (-((m:ℝ)*x)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (m:ℝ) * x ≤ Real.exp ((m:ℝ) * x - 1) := by
    linarith [Real.add_one_le_exp ((m:ℝ)*x - 1)]
  have key : ((m:ℝ)*x) * Real.exp (-((m:ℝ)*x)) ≤ Real.exp (-1) := by
    calc ((m:ℝ)*x) * Real.exp (-((m:ℝ)*x))
        ≤ Real.exp ((m:ℝ)*x-1) * Real.exp (-((m:ℝ)*x)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  calc x * (1-x)^m ≤ x * Real.exp (-((m:ℝ)*x)) := mul_le_mul_of_nonneg_left h1 hx0
    _ = (((m:ℝ)*x) * Real.exp (-((m:ℝ)*x))) / m := by field_simp
    _ ≤ Real.exp (-1) / m := div_le_div_of_nonneg_right key hmpos.le
    _ = 1 / (Real.exp 1 * m) := by rw [Real.exp_neg]; field_simp
lemma prod_power {X : Type} [Fintype X] (m : ℕ) (f : X → ℝ) :
    ∑ x : Fin m → X, ∏ j, f (x j) = (∑ x, f x) ^ m := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  simp
lemma prob_bound {X : Type} [Fintype X] (m : ℕ) (bw : X → ℝ) (hbw : ∀ x, 0 ≤ bw x)
    (ind : (Fin m → X) → ℝ) (hind0 : ∀ v, 0 ≤ ind v) (hind1 : ∀ v, ind v ≤ 1)
    (A B : X → Prop) [DecidablePred A] [DecidablePred B]
    (hE : ∀ v, ind v ≠ 0 → (∀ i, ¬ A (v i)) ∨ (∀ j, ¬ B (v j))) :
    ∑ v : Fin m → X, (∏ j, bw (v j)) * ind v ≤
      (∑ x, if A x then 0 else bw x) ^ m + (∑ x, if B x then 0 else bw x) ^ m := by
  rw [← prod_power, ← prod_power, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hprod : 0 ≤ ∏ j, bw (v j) := Finset.prod_nonneg (fun j _ => hbw _)
  have hA0 : 0 ≤ ∏ j, (if A (v j) then 0 else bw (v j)) :=
    Finset.prod_nonneg (fun j _ => by split_ifs <;> simp [hbw])
  have hB0 : 0 ≤ ∏ j, (if B (v j) then 0 else bw (v j)) :=
    Finset.prod_nonneg (fun j _ => by split_ifs <;> simp [hbw])
  by_cases h : ind v = 0
  · rw [h, mul_zero]; exact add_nonneg hA0 hB0
  · have hle : (∏ j, bw (v j)) * ind v ≤ ∏ j, bw (v j) := by
      have := hind1 v; nlinarith
    rcases hE v h with hA | hB
    · have : ∏ j, (if A (v j) then 0 else bw (v j)) = ∏ j, bw (v j) :=
        Finset.prod_congr rfl (fun j _ => by simp [hA j])
      linarith
    · have : ∏ j, (if B (v j) then 0 else bw (v j)) = ∏ j, bw (v j) :=
        Finset.prod_congr rfl (fun j _ => by simp [hB j])
      linarith
variable {n : ℕ} {A : Type} [Fintype A] (c : A → Pauli n → ℂ) (S : A → Finset (Fin n))
def pf (bw : Pauli n → ℝ) (P Q : Pauli n) : ℝ :=
  ∑ q, if restr (support P) q = Q then bw q else 0
lemma pf_nonneg (bw : Pauli n → ℝ) (hbw0 : ∀ q, 0 ≤ bw q) (P Q : Pauli n) :
    0 ≤ pf bw P Q :=
  Finset.sum_nonneg (fun q _ => by split_ifs <;> simp [hbw0])
lemma pf_le_one (bw : Pauli n → ℝ) (hbw0 : ∀ q, 0 ≤ bw q) (hsum : ∑ q, bw q = 1)
    (P Q : Pauli n) : pf bw P Q ≤ 1 := by
  rw [← hsum]; exact Finset.sum_le_sum (fun q _ => by split_ifs <;> simp [hbw0])
lemma one_sub_pf (bw : Pauli n → ℝ) (hsum : ∑ q, bw q = 1) (P Q : Pauli n) :
    (∑ q, if restr (support P) q = Q then 0 else bw q) = 1 - pf bw P Q := by
  rw [← hsum, pf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs <;> ring
lemma Dq_le_pf (Γ : ℝ) (hΓ : 0 < Γ) (bw : Pauli n → ℝ)
    (hbw : ∀ q, bw q = Γ⁻¹ * ∑ a, Complex.normSq (c a q)) (P Q : Pauli n) :
    Dq c S P Q ≤ Γ * pf bw P Q := by
  refine (Dq_le_fiber c S P Q).trans (le_of_eq ?_)
  rw [pf, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs
  · rw [hbw]; field_simp
  · simp
lemma term_bound (m : ℕ) (hm : 1 ≤ m) (Γ : ℝ) (hΓ : 0 < Γ) (bw : Pauli n → ℝ)
    (hbw0 : ∀ q, 0 ≤ bw q) (hsum : ∑ q, bw q = 1)
    (hbw : ∀ q, bw q = Γ⁻¹ * ∑ a, Complex.normSq (c a q)) (P Q : Pauli n) :
    Dq c S P Q * (1 - pf bw P Q)^m ≤ Γ / (Real.exp 1 * m) := by
  have h0 := pf_nonneg bw hbw0 P Q
  have h1 := pf_le_one bw hbw0 hsum P Q
  calc Dq c S P Q * (1 - pf bw P Q)^m ≤ (Γ * pf bw P Q) * (1 - pf bw P Q)^m :=
        mul_le_mul_of_nonneg_right (Dq_le_pf c S Γ hΓ bw hbw P Q) (pow_nonneg (by linarith) _)
    _ = Γ * (pf bw P Q * (1 - pf bw P Q)^m) := by ring
    _ ≤ Γ * (1 / (Real.exp 1 * m)) :=
        mul_le_mul_of_nonneg_left (xexp_le _ m hm h0 h1) hΓ.le
    _ = Γ / (Real.exp 1 * m) := by ring
lemma Wt_nonneg (P : Pauli n) : 0 ≤ Wt c S P := by
  rw [← sum_Dq]; exact Finset.sum_nonneg (fun Q _ => Dq_nonneg c S P Q)
lemma starP_mem_RS (P Q : Pauli n) (hQ : Q ∈ RS P) : starP P Q ∈ RS P := by
  simp only [RS, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
  exact support_starP_subset P Q hQ
lemma perP_aux (m : ℕ) (hm : 1 ≤ m) (Γ : ℝ) (hΓ : 0 < Γ)
    (hloc : ∀ a q, c a q ≠ 0 → support q ⊆ S a)
    (bw : Pauli n → ℝ) (hbw0 : ∀ q, 0 ≤ bw q) (hsum : ∑ q, bw q = 1)
    (hbw : ∀ q, bw q = Γ⁻¹ * ∑ a, Complex.normSq (c a q)) (P : Pauli n) (aP pr : ℝ)
    (haP : |aP| ≤ Γ⁻¹ * ‖∑ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q‖)
    (hpr0 : 0 ≤ pr) (hpr : ∀ Q, pr ≤ (1 - pf bw P Q)^m + (1 - pf bw P (starP P Q))^m) :
    aP^2 * pr ≤ 2 * ((RS P).card : ℝ)^2 * Wt c S P / (Γ * Real.exp 1 * m) := by
  set N : ℝ := ((RS P).card : ℝ) with hN
  set W := Wt c S P with hW
  have hW0 : 0 ≤ W := Wt_nonneg c S P
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hstep1 : |aP| ≤ Γ⁻¹ * ∑ Q ∈ RS P, ‖Bq c P Q‖ :=
    haP.trans (mul_le_mul_of_nonneg_left (norm_Z_le c P) (inv_nonneg.2 hΓ.le))
  have hstep2 : aP^2 ≤ Γ⁻¹^2 * (N * ∑ Q ∈ RS P, ‖Bq c P Q‖^2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := RS P) (f := fun Q => ‖Bq c P Q‖)
    have hsq : aP^2 ≤ (Γ⁻¹ * ∑ Q ∈ RS P, ‖Bq c P Q‖)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hstep1 2
    calc aP^2 ≤ _ := hsq
     _ = Γ⁻¹^2 * (∑ Q ∈ RS P, ‖Bq c P Q‖)^2 := by ring
     _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hBsum : (∑ Q ∈ RS P, ‖Bq c P Q‖^2) * pr ≤ N * (2 * (W * (Γ / (Real.exp 1 * m)))) := by
    rw [Finset.sum_mul]
    calc ∑ Q ∈ RS P, ‖Bq c P Q‖^2 * pr ≤ ∑ Q ∈ RS P, 2 * (W * (Γ / (Real.exp 1 * m))) := by
          refine Finset.sum_le_sum (fun Q hQ => ?_)
          have hQ' := starP_mem_RS P Q hQ
          have hD1 := Dq_le_Wt c S P Q hQ
          have hD2 := Dq_le_Wt c S P _ hQ'
          have hd1 := Dq_nonneg c S P Q
          have hd2 := Dq_nonneg c S P (starP P Q)
          have hT1 := term_bound c S m hm Γ hΓ bw hbw0 hsum hbw P Q
          have hT2 := term_bound c S m hm Γ hΓ bw hbw0 hsum hbw P (starP P Q)
          have hp1 := pf_le_one bw hbw0 hsum P Q
          have hp2 := pf_le_one bw hbw0 hsum P (starP P Q)
          have hX1 : 0 ≤ (1 - pf bw P Q)^m := pow_nonneg (by linarith) _
          have hX2 : 0 ≤ (1 - pf bw P (starP P Q))^m := pow_nonneg (by linarith) _
          have hB := Bq_sq_le c S P Q hloc
          set X1 := (1 - pf bw P Q)^m
          set X2 := (1 - pf bw P (starP P Q))^m
          set D1 := Dq c S P Q
          set D2 := Dq c S P (starP P Q)
          set T := Γ / (Real.exp 1 * m)
          have e1 : ‖Bq c P Q‖^2 * pr ≤ D1 * D2 * (X1 + X2) :=
            mul_le_mul hB (hpr Q) hpr0 (mul_nonneg hd1 hd2)
          have e2 : D2 * (D1 * X1) ≤ W * T :=
            mul_le_mul hD2 hT1 (mul_nonneg hd1 hX1) hW0
          have e3 : D1 * (D2 * X2) ≤ W * T :=
            mul_le_mul hD1 hT2 (mul_nonneg hd2 hX2) hW0
          nlinarith
      _ = N * (2 * (W * (Γ / (Real.exp 1 * m)))) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  calc aP^2 * pr ≤ Γ⁻¹^2 * (N * ∑ Q ∈ RS P, ‖Bq c P Q‖^2) * pr :=
        mul_le_mul_of_nonneg_right hstep2 hpr0
    _ = Γ⁻¹^2 * N * ((∑ Q ∈ RS P, ‖Bq c P Q‖^2) * pr) := by ring
    _ ≤ Γ⁻¹^2 * N * (N * (2 * (W * (Γ / (Real.exp 1 * m))))) :=
        mul_le_mul_of_nonneg_left hBsum (by positivity)
    _ = 2 * N^2 * W / (Γ * Real.exp 1 * m) := by
        field_simp
lemma perP (k m : ℕ) (hm : 1 ≤ m) (Γ : ℝ) (hΓ : 0 < Γ)
    (hloc : ∀ a q, c a q ≠ 0 → support q ⊆ S a) (hS : ∀ a, (S a).card ≤ k)
    (bw : Pauli n → ℝ) (hbw0 : ∀ q, 0 ≤ bw q) (hsum : ∑ q, bw q = 1)
    (hbw : ∀ q, bw q = Γ⁻¹ * ∑ a, Complex.normSq (c a q)) (P : Pauli n) (aP pr : ℝ)
    (haP : |aP| ≤ Γ⁻¹ * ‖∑ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q‖)
    (hpr0 : 0 ≤ pr) (hpr : ∀ Q, pr ≤ (1 - pf bw P Q)^m + (1 - pf bw P (starP P Q))^m) :
    aP^2 * pr ≤ 2 * (16:ℝ)^k * Wt c S P / (Γ * Real.exp 1 * m) := by
  have h := perP_aux c S m hm Γ hΓ hloc bw hbw0 hsum hbw P aP pr haP hpr0 hpr
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  by_cases hk : (support P).card ≤ k
  · refine h.trans ?_
    have hc : ((RS P).card : ℝ)^2 ≤ (16:ℝ)^k := by
      rw [RS, card_support_subset]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
      exact pow_le_pow_right₀ (by norm_num) hk
    have hW0 := Wt_nonneg c S P
    have hden : 0 < Γ * Real.exp 1 * m := by positivity
    apply div_le_div_of_nonneg_right _ hden.le
    have := mul_le_mul_of_nonneg_right hc hW0
    nlinarith
  · have hW : Wt c S P = 0 := Wt_eq_zero c S P k hS (by omega)
    rw [hW] at h ⊢
    simpa using h
lemma sum_Wt (k : ℕ) (hS : ∀ a, (S a).card ≤ k) :
    ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, Wt c S P ≤
      ((4:ℝ)^k - 1) * ∑ a, ∑ q, Complex.normSq (c a q) := by
  classical
  unfold Wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hX : 0 ≤ ∑ q, Complex.normSq (c a q) :=
    Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hX
  have hcard : ((Finset.univ : Finset (Pauli n)).erase 0).filter (fun P => support P ⊆ S a) =
      (Finset.univ.filter (fun P : Pauli n => support P ⊆ S a)).erase 0 := by
    rw [Finset.filter_erase]
  rw [hcard, Finset.card_erase_of_mem, card_support_subset]
  · have h1 : 1 ≤ 4 ^ (S a).card := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1]
    push_cast
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (hS a)
    linarith
  · simp [support]
end LindbladTolerant.Testing.E41
namespace LindbladTolerant.Testing.E41
open LindbladTolerant.Testing LindbladTolerant.Testing.PL
variable {n : ℕ}
lemma trace_outer_outer {I : Type} [Fintype I] (u v : I → ℂ) :
    (outer u u * outer v v).trace =
      (∑ i, star (u i) * v i) * star (∑ i, star (u i) * v i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, star_sum, star_mul', star_star,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
lemma sqrt_sq_c : ((Real.sqrt (2^n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (2^n : ℝ) : ℝ) : ℂ) = (2:ℂ)^n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
lemma ket_mul_star (L : Op (Qubits n)) (x y : Qubits n × Qubits n) :
    ket L x * star (ket L y) = L x.1 x.2 * star (L y.1 y.2) / 2^n := by
  simp only [ket, card_qubits]
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, sqrt_sq_c]
lemma trace_mul_traceSystem_outer (M L : Op (Qubits n)) :
    (M * traceSystem (outer (ket L) (ket L))).trace = (L * Mᵀ * Lᴴ).trace / 2^n := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceSystem, outer, ket_mul_star,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, Finset.sum_div, Finset.mul_sum,
    Finset.sum_mul]
  rw [show (∑ j, ∑ i, ∑ x, M j i * (L x i * star (L x j) / 2^n)) =
      ∑ j, ∑ x, ∑ i, M j i * (L x i * star (L x j) / 2^n) from
      Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun i _ => by ring)))
def sP (P : Pauli n) : ℂ := ∏ i, (if P i = 2 then -1 else 1 : ℂ)
lemma norm_sP (P : Pauli n) : ‖sP P‖ = 1 := by
  unfold sP; rw [norm_prod]
  exact Finset.prod_eq_one (fun i _ => by split_ifs <;> simp)
lemma trace_L_PT_LH (P : Pauli n) (L : Op (Qubits n)) :
    (L * (pauliMatrix P)ᵀ * Lᴴ).trace = sP P * ((2:ℂ)^n *
      ∑ q, pauliCoefficient L q * conj (pauliCoefficient L (starP P q)) * phaseP P q) := by
  set c := pauliCoefficient L with hc
  have hL : L = ∑ q, c q • pauliMatrix q := pauli_expansion L
  have hLH : Lᴴ = ∑ q, conj (c q) • pauliMatrix q := by
    conv_lhs => rw [hL]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Matrix.conjTranspose_smul, (pauliMatrix_isHermitian q).eq]; rfl
  have key : ∀ q q', (pauliMatrix q * pauliMatrix P * pauliMatrix q').trace =
      phaseP P q * (if starP P q = q' then (2:ℂ)^n else 0) := by
    intro q q'
    rw [pauliMatrix_mul, Matrix.smul_mul, Matrix.trace_smul, trace_pauli_mul]; rfl
  rw [pauliMatrix_transpose, hLH]
  conv_lhs => rw [hL]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, key]
  have hinv : Function.Involutive (starP P) := starP_starP P
  rw [← Equiv.sum_comp hinv.toPerm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [Function.Involutive.coe_toPerm, (starP_injective P).eq_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold sP
  ring
lemma trace_P_traceSystem (P : Pauli n) (L : Op (Qubits n)) :
    (pauliMatrix P * traceSystem (outer (ket L) (ket L))).trace = sP P *
      ∑ q, pauliCoefficient L q * conj (pauliCoefficient L (starP P q)) * phaseP P q := by
  rw [trace_mul_traceSystem_outer, trace_L_PT_LH]
  field_simp
variable {A : Type} [Fintype A]
lemma traceSystem_smul (z : ℂ) (X : Op (Qubits n × Qubits n)) :
    traceSystem (z • X) = z • traceSystem X := by
  ext i j; simp [traceSystem, Finset.mul_sum]
lemma traceSystem_sum (X : A → Op (Qubits n × Qubits n)) :
    traceSystem (∑ a, X a) = ∑ a, traceSystem (X a) := by
  ext i j; simp only [traceSystem, Matrix.sum_apply]; rw [Finset.sum_comm]
def sigmaOf (Γ : ℝ) (L : A → Op (Qubits n)) : Op (Qubits n × Qubits n) :=
  ((Γ:ℂ))⁻¹ • ∑ a, outer (ket (L a)) (ket (L a))
lemma bellWeight_sigmaOf (Γ : ℝ) (L : A → Op (Qubits n)) (p : Pauli n) :
    bellWeight (sigmaOf Γ L) p = Γ⁻¹ * ∑ a, Complex.normSq (pauliCoefficient (L a) p) := by
  unfold bellWeight sigmaOf
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_outer_outer, ket_pauli_inner_ket, smul_eq_mul]
  have : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => Complex.mul_conj z
  simp only [this]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
lemma marginal_sigmaOf (Γ : ℝ) (L : A → Op (Qubits n)) (P : Pauli n) :
    marginalCoefficient (sigmaOf Γ L) P = (((Γ:ℂ))⁻¹ * (sP P * ∑ a, ∑ q,
      pauliCoefficient (L a) q * conj (pauliCoefficient (L a) (starP P q)) * phaseP P q)).re := by
  unfold marginalCoefficient sigmaOf
  rw [traceSystem_smul, traceSystem_sum, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum]
  simp only [trace_P_traceSystem, smul_eq_mul]
  rw [← Finset.mul_sum]
lemma abs_marginal (Γ : ℝ) (hΓ : 0 < Γ) (L : A → Op (Qubits n)) (P : Pauli n) :
    |marginalCoefficient (sigmaOf Γ L) P| ≤ Γ⁻¹ * ‖∑ a, ∑ q,
      pauliCoefficient (L a) q * conj (pauliCoefficient (L a) (starP P q)) * phaseP P q‖ := by
  rw [marginal_sigmaOf]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_sP, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΓ.le]
  ring
lemma trace_re_sum_outer (L : A → Op (Qubits n)) :
    (∑ a, outer (ket (L a)) (ket (L a))).trace.re =
      ∑ a, ∑ q, Complex.normSq (pauliCoefficient (L a) q) := by
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← ket_norm_sq]
  simp only [Matrix.trace, Matrix.diag, outer, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ket (L a) i * star (ket (L a) i) = (Complex.normSq (ket (L a) i) : ℂ) :=
    Complex.mul_conj _
  rw [this, Complex.ofReal_re]
end LindbladTolerant.Testing.E41
namespace LindbladTolerant.Testing.E41
open LindbladTolerant.Testing LindbladTolerant.Testing.PL
variable {n : ℕ} {A : Type} [Fintype A] (c : A → Pauli n → ℂ) (S : A → Finset (Fin n))
lemma aP_zero (Γ : ℝ) (hΓ : 0 < Γ) (hloc : ∀ a q, c a q ≠ 0 → support q ⊆ S a)
    (P : Pauli n) (aP : ℝ)
    (haP : |aP| ≤ Γ⁻¹ * ‖∑ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q‖)
    (hW : Wt c S P = 0) : aP = 0 := by
  have hB : ∀ Q ∈ RS P, ‖Bq c P Q‖ = 0 := by
    intro Q hQ
    have h1 := Bq_sq_le c S P Q hloc
    have h2 := Dq_le_Wt c S P Q hQ
    have h3 := Dq_le_Wt c S P _ (starP_mem_RS P Q hQ)
    have h4 := Dq_nonneg c S P Q
    have h5 := Dq_nonneg c S P (starP P Q)
    rw [hW] at h2 h3
    have h6 : Dq c S P Q = 0 := le_antisymm h2 h4
    rw [h6, zero_mul] at h1
    have := norm_nonneg (Bq c P Q)
    nlinarith
  have hZ := norm_Z_le c P
  rw [Finset.sum_eq_zero hB] at hZ
  have hZ0 : ‖∑ a, ∑ q, c a q * conj (c a (starP P q)) * phaseP P q‖ = 0 :=
    le_antisymm hZ (norm_nonneg _)
  rw [hZ0, mul_zero] at haP
  exact abs_nonpos_iff.1 haP
end LindbladTolerant.Testing.E41
open LindbladTolerant.Testing LindbladTolerant.Testing.PL LindbladTolerant.Testing.E41
theorem solution_test {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hp : 0 < rate g)
    (hcj : ∀ r : LindbladRepresentation n, representationC r = canonicalC (generator r)) :
    (∀ q : Fin m → Pauli n, 0 < discoveryWeight (jumpState g hp) q →
      (∀ j, weight (q j) ≤ k) ∧ (candidateSet k q).card ≤ 16^k * m^2) ∧
    (∑ q : Fin m → Pauli n, discoveryWeight (jumpState g hp) q *
      (marginalG (jumpState g hp) - candidateG (jumpState g hp) (candidateSet k q))) ≤
      2 * (16 : ℝ)^k * ((4 : ℝ)^k - 1) / (Real.exp 1 * (m : ℝ)) := by
  obtain ⟨r, hr, hlocal⟩ := hl
  set L := r.jump with hLdef
  set c : Fin r.count → Pauli n → ℂ := fun a q => pauliCoefficient (L a) q with hcdef
  have hC : canonicalC g = ∑ a, outer (ket (L a)) (ket (L a)) := by
    rw [← hr, ← hcj r]; rfl
  have hΓ : rate g = ∑ a, ∑ q, Complex.normSq (c a q) := by
    unfold rate; rw [hC, trace_re_sum_outer]
  set Γ := rate g with hΓdef
  have hσ : jumpState g hp = sigmaOf Γ L := by
    unfold jumpState sigmaOf; rw [hC]
  rw [hσ]
  choose S hScard hSloc using hlocal
  have hloc : ∀ a q, c a q ≠ 0 → support q ⊆ S a := by
    intro a q hq
    by_contra h
    exact hq (hSloc a q h)
  set bw : Pauli n → ℝ := bellWeight (sigmaOf Γ L) with hbwdef
  have hbw : ∀ q, bw q = Γ⁻¹ * ∑ a, Complex.normSq (c a q) := fun q =>
    bellWeight_sigmaOf Γ L q
  have hbw0 : ∀ q, 0 ≤ bw q := by
    intro q; rw [hbw]
    exact mul_nonneg (inv_nonneg.2 hp.le)
      (Finset.sum_nonneg (fun a _ => Complex.normSq_nonneg _))
  have hsum : ∑ q, bw q = 1 := by
    simp only [hbw]
    rw [← Finset.mul_sum, Finset.sum_comm, ← hΓ]
    exact inv_mul_cancel₀ hp.ne'
  have hwt : ∀ q, bw q ≠ 0 → weight q ≤ k := by
    intro q hq
    have : ∃ a, c a q ≠ 0 := by
      by_contra h
      push Not at h
      apply hq; rw [hbw]; simp [h]
    obtain ⟨a, ha⟩ := this
    exact (Finset.card_le_card (hloc a q ha)).trans (hScard a)
  refine ⟨?_, ?_⟩
  · intro q hq
    have hne : ∀ j, bw (q j) ≠ 0 := by
      intro j
      exact (Finset.prod_ne_zero_iff.1 hq.ne') j (Finset.mem_univ _)
    have hw : ∀ j, weight (q j) ≤ k := fun j => hwt _ (hne j)
    refine ⟨hw, ?_⟩
    have hsub : candidateSet k q ⊆ (Finset.univ : Finset (Fin m × Fin m)).biUnion
        (fun ij => Finset.univ.filter (fun p : Pauli n =>
          support p ⊆ support (q ij.1) ∪ support (q ij.2))) := by
      intro p hp'
      simp only [candidateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      obtain ⟨_, _, i, j, hij⟩ := hp'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨(i, j), hij⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ ij : Fin m × Fin m, (Finset.univ.filter (fun p : Pauli n =>
          support p ⊆ support (q ij.1) ∪ support (q ij.2))).card
        ≤ ∑ _ij : Fin m × Fin m, 16 ^ k := by
          refine Finset.sum_le_sum (fun ij _ => ?_)
          rw [card_support_subset]
          have h1 := Finset.card_union_le (support (q ij.1)) (support (q ij.2))
          have h2 := hw ij.1
          have h3 := hw ij.2
          unfold weight at h2 h3
          calc 4 ^ (support (q ij.1) ∪ support (q ij.2)).card ≤ 4 ^ (2 * k) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 16 ^ k := by rw [pow_mul]; norm_num
      _ = 16 ^ k * m ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
          ring
  · set σ := sigmaOf Γ L with hσdef
    set ind : Pauli n → (Fin m → Pauli n) → ℝ :=
      fun P v => if P ∈ candidateSet k v then 0 else 1 with hinddef
    have hdiff : ∀ v, marginalG σ - candidateG σ (candidateSet k v) =
        ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, (marginalCoefficient σ P)^2 * ind P v := by
      intro v
      have hsub : candidateSet k v ⊆ (Finset.univ : Finset (Pauli n)).erase 0 := by
        intro P hP
        simp only [candidateSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact Finset.mem_erase.2 ⟨hP.1, Finset.mem_univ _⟩
      have e1 : ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0,
          (if P ∈ candidateSet k v then (marginalCoefficient σ P)^2 else 0) =
          ∑ P ∈ candidateSet k v, (marginalCoefficient σ P)^2 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
      have e2 : ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, (marginalCoefficient σ P)^2 =
          ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, (marginalCoefficient σ P)^2 * ind P v +
          ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0,
            (if P ∈ candidateSet k v then (marginalCoefficient σ P)^2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun P _ => ?_)
        simp only [hinddef]
        split_ifs <;> ring
      unfold marginalG candidateG
      linarith
    set pr : Pauli n → ℝ := fun P => ∑ v : Fin m → Pauli n, (∏ j, bw (v j)) * ind P v with hprdef
    have hLHS : ∑ v : Fin m → Pauli n, discoveryWeight σ v *
        (marginalG σ - candidateG σ (candidateSet k v)) =
        ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, (marginalCoefficient σ P)^2 * pr P := by
      simp only [hdiff, Finset.mul_sum, hprdef]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun v _ => ?_))
      unfold discoveryWeight
      ring
    rw [hLHS]
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm
    have hper : ∀ P ∈ (Finset.univ : Finset (Pauli n)).erase 0,
        (marginalCoefficient σ P)^2 * pr P ≤ 2 * (16:ℝ)^k * Wt c S P / (Γ * Real.exp 1 * m) := by
      intro P hP0
      have hP0' : P ≠ 0 := (Finset.mem_erase.1 hP0).1
      have haP := abs_marginal Γ hp L P
      by_cases hPk : weight P ≤ k
      · have hind0 : ∀ v, 0 ≤ ind P v := fun v => by simp only [hinddef]; split_ifs <;> norm_num
        have hind1 : ∀ v, ind P v ≤ 1 := fun v => by simp only [hinddef]; split_ifs <;> norm_num
        have hpr0 : 0 ≤ pr P := Finset.sum_nonneg (fun v _ =>
          mul_nonneg (Finset.prod_nonneg (fun j _ => hbw0 _)) (hind0 v))
        have hpr : ∀ Q, pr P ≤ (1 - pf bw P Q)^m + (1 - pf bw P (starP P Q))^m := by
          intro Q
          have hE : ∀ v, ind P v ≠ 0 → (∀ i, ¬ restr (support P) (v i) = Q) ∨
              (∀ j, ¬ restr (support P) (v j) = starP P Q) := by
            intro v hv
            by_contra hcon
            push Not at hcon
            obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcon
            have hcov := cover P Q (v i) (v j) hi hj
            apply hv
            simp only [hinddef]
            rw [if_pos]
            simp only [candidateSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hP0', hPk, i, j, hcov⟩
          have := prob_bound m bw hbw0 (ind P) hind0 hind1
            (fun x => restr (support P) x = Q) (fun x => restr (support P) x = starP P Q) hE
          rw [one_sub_pf bw hsum, one_sub_pf bw hsum] at this
          exact this
        exact perP c S k m hm Γ hp hloc hScard bw hbw0 hsum hbw P _ _ haP hpr0 hpr
      · have hW : Wt c S P = 0 := Wt_eq_zero c S P k hScard (by unfold weight at hPk; omega)
        have ha0 : marginalCoefficient σ P = 0 := aP_zero c S Γ hp hloc P _ haP hW
        rw [ha0, hW]; simp
    refine (Finset.sum_le_sum hper).trans ?_
    have hsW := sum_Wt c S k hScard
    rw [← hΓ] at hsW
    have hden : 0 < Γ * Real.exp 1 * m := by positivity
    have e3 : ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0,
        2 * (16:ℝ)^k * Wt c S P / (Γ * Real.exp 1 * m) =
        (2 * (16:ℝ)^k / (Γ * Real.exp 1 * m)) *
          ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, Wt c S P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      ring
    rw [e3]
    have h16 : 0 ≤ 2 * (16:ℝ)^k / (Γ * Real.exp 1 * m) := by positivity
    calc (2 * (16:ℝ)^k / (Γ * Real.exp 1 * m)) *
          ∑ P ∈ (Finset.univ : Finset (Pauli n)).erase 0, Wt c S P
        ≤ (2 * (16:ℝ)^k / (Γ * Real.exp 1 * m)) * (((4:ℝ)^k - 1) * Γ) :=
          mul_le_mul_of_nonneg_left hsW h16
      _ = 2 * (16 : ℝ)^k * ((4 : ℝ)^k - 1) / (Real.exp 1 * (m : ℝ)) := by
          field_simp
theorem solution {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hp : 0 < rate g) :
    (∀ q : Fin m → Pauli n, 0 < discoveryWeight (jumpState g hp) q →
      (∀ j, weight (q j) ≤ k) ∧ (candidateSet k q).card ≤ 16^k * m^2) ∧
    (∑ q : Fin m → Pauli n, discoveryWeight (jumpState g hp) q *
      (marginalG (jumpState g hp) - candidateG (jumpState g hp) (candidateSet k q))) ≤
      2 * (16 : ℝ)^k * ((4 : ℝ)^k - 1) / (Real.exp 1 * (m : ℝ)) :=
  solution_test hn hk hm g hl hp (fun r => (canonical_jump_block hn r).2.1)
