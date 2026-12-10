-- Prove2me | solution 1 for OptBins.cuckoo_stash
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T22:00:00.271554+00:00
-- url     : https://prove2.me/submissions/69941ed2-7c09-427d-a7a7-e4f3e209a79d

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBinsSol

open Finset OptBins

lemma load_eq_sum {n B : ℕ} (f : Fin n → Fin B) (j : Fin B) :
    load f j = ∑ i, if f i = j then 1 else 0 := by
  unfold load; rw [Finset.card_filter]

lemma load_cons {n B : ℕ} (a : Fin B) (g : Fin n → Fin B) (j : Fin B) :
    load (Fin.cons a g : Fin (n + 1) → Fin B) j = load g j + if a = j then 1 else 0 := by
  rw [load_eq_sum, load_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_load {n B : ℕ} (f : Fin n → Fin B) : ∑ j, load f j = n := by
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))]
  simp

/-- the number of throws with load vector `L` -/
noncomputable def cnt (n B : ℕ) (L : Fin B → ℕ) : ℕ :=
  (univ.filter fun f : Fin n → Fin B => load f = L).card

lemma cnt_succ (n B : ℕ) (L : Fin B → ℕ) :
    cnt (n + 1) B L = ∑ a : Fin B, if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0 := by
  unfold cnt
  rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (load (Fin.consEquiv (fun _ : Fin (n+1) => Fin B) (a, g)) = L) ↔
        load g = L - Pi.single a 1 := by
      change load (Fin.cons a g : Fin (n+1) → Fin B) = L ↔ _
      constructor
      · intro h; funext j
        have hj' := congrFun h j
        rw [load_cons] at hj'
        by_cases hj : a = j
        · subst hj; simp at hj' ⊢; omega
        · simp [hj, Pi.single_apply, Ne.symm hj] at hj' ⊢; omega
      · intro h; funext j; rw [load_cons, h]
        by_cases hj : a = j
        · subst hj; simp; omega
        · simp [hj, Pi.single_apply, Ne.symm hj]
    simp only [this]
  · apply Finset.sum_eq_zero
    intro g _
    rw [if_neg]
    intro h
    have := congrFun h a
    change load (Fin.cons a g : Fin (n+1) → Fin B) a = L a at this
    rw [load_cons, if_pos rfl] at this
    exact ha (by rw [← this]; exact Nat.le_add_left 1 _)

lemma cnt_mul (n B : ℕ) : ∀ L : Fin B → ℕ, ∑ j, L j = n →
    cnt n B L * ∏ j, (L j).factorial = n.factorial := by
  induction n with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      funext j; exact (Finset.sum_eq_zero_iff.mp hL) j (mem_univ _)
    subst hL0
    unfold cnt
    simp only [Pi.zero_apply, Nat.factorial_zero, prod_const_one, mul_one]
    rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; funext j; simp [load]
  | succ n ih =>
    intro L hL
    rw [cnt_succ, Finset.sum_mul]
    have key : ∀ a : Fin B, (if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0) *
        ∏ j, (L j).factorial = n.factorial * L a := by
      intro a
      split_ifs with ha
      · obtain ⟨L', hL'⟩ : ∃ L' : Fin B → ℕ, L' = L - Pi.single a 1 := ⟨_, rfl⟩
        rw [← hL']
        have hLj : ∀ j, L' j = L j - if j = a then 1 else 0 := by
          intro j; rw [hL']; by_cases hj : j = a
          · subst hj; simp
          · simp [hj]
        have hprod : ∏ j, (L j).factorial = L a * ∏ j, (L' j).factorial := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ a),
            ← Finset.mul_prod_erase univ (fun j => (L' j).factorial) (mem_univ a)]
          have h1 : ∏ x ∈ univ.erase a, (L x).factorial =
              ∏ x ∈ univ.erase a, (L' x).factorial := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have : x ≠ a := Finset.ne_of_mem_erase hx
            rw [hLj x, if_neg this, Nat.sub_zero]
          rw [h1, hLj a, if_pos rfl, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
        have hsum : ∑ j, L' j = n := by
          have e : ∀ j, L j = L' j + if j = a then 1 else 0 := by
            intro j; rw [hLj j]; by_cases hj : j = a
            · subst hj; simp; omega
            · simp [hj]
          have : ∑ j, L j = ∑ j, L' j + 1 := by
            rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
            simp
          omega
        rw [hprod, mul_left_comm, ih _ hsum, mul_comm]
      · simp; omega
    rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, hL, Nat.factorial_succ]
    ring

open OblivCircuit in
theorem load_mult_real (n B : ℕ) (hB : 0 < B) (L : Fin B → ℕ) (hL : ∑ j, L j = n) :
    uprob (fun f : Fin n → Fin B => load f = L)
      = (n.factorial : ℝ) / (∏ j, ((L j).factorial : ℝ)) / (B : ℝ) ^ n := by
  classical
  unfold uprob
  have h := cnt_mul n B L hL
  unfold cnt at h
  have hp : (0 : ℝ) < ∏ j, ((L j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_left_inj' (by positivity), eq_div_iff hp.ne']
  have h' : ((Finset.univ.filter fun f : Fin n → Fin B => load f = L).card : ℝ) *
      ∏ j, ((L j).factorial : ℝ) = n.factorial := by exact_mod_cast h
  convert h' using 3
  congr 1
  ext f
  simp

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    uprob E = uprob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma uprob_eq_zero {Ω : Type*} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) :
    uprob E = 0 := by
  classical
  unfold uprob
  rw [Finset.filter_false_of_mem (fun ω _ => h ω)]
  simp

lemma inner_sum {m : ℕ} (b : Fin (m + m)) :
    (∑ j : Fin m, if b = Fin.castAdd m j then 1 else 0) = if (b : ℕ) < m then 1 else 0 := by
  refine Fin.addCases (fun j0 => ?_) (fun j0 => ?_) b
  · have : ∀ j : Fin m, (Fin.castAdd m j0 = Fin.castAdd m j) ↔ (j0 = j) := fun j =>
      (Fin.castAdd_injective m m).eq_iff
    simp only [this, Finset.sum_ite_eq, mem_univ, if_true, Fin.val_castAdd, j0.isLt]
  · have : ∀ j : Fin m, Fin.natAdd m j0 ≠ Fin.castAdd m j := by
      intro j h; have := congrArg Fin.val h; simp at this; omega
    simp only [this, if_false, Finset.sum_const_zero, Fin.val_natAdd]
    rw [if_neg]; omega

lemma lowCount_eq_sum {n m : ℕ} (f : Fin n → Fin (m + m)) :
    lowCount f = ∑ j, lowLoads f j := by
  unfold lowCount lowLoads
  simp only [load_eq_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => (inner_sum (f i)).symm

lemma sum_low_high {n m : ℕ} (f : Fin n → Fin (m + m)) :
    ∑ j, lowLoads f j + ∑ j, highLoads f j = n := by
  have := sum_load f
  rw [Fin.sum_univ_add] at this
  exact this

lemma load_eq_append_iff {n m : ℕ} (f : Fin n → Fin (m + m)) (L₁ L₂ : Fin m → ℕ) :
    load f = Fin.append L₁ L₂ ↔ lowLoads f = L₁ ∧ highLoads f = L₂ := by
  constructor
  · intro h
    constructor <;> funext j
    · simp only [lowLoads, h, Fin.append_left]
    · simp only [highLoads, h, Fin.append_right]
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact congrFun h1 j
    · rw [Fin.append_right]; exact congrFun h2 j

theorem bin_split_real (n m x : ℕ) (hm : 0 < m) (hx : x ≤ n) (L₁ L₂ : Fin m → ℕ) :
    uprob (fun f : Fin n → Fin (m + m) =>
        lowCount f = x ∧ lowLoads f = L₁ ∧ highLoads f = L₂)
      = ((n.choose x : ℝ) / 2 ^ n)
        * uprob (fun g : Fin x → Fin m => load g = L₁)
        * uprob (fun h : Fin (n - x) → Fin m => load h = L₂) := by
  by_cases h1 : ∑ j, L₁ j = x
  · by_cases h2 : ∑ j, L₂ j = n - x
    · rw [uprob_congr (F := fun f : Fin n → Fin (m + m) => load f = Fin.append L₁ L₂)]
      swap
      · intro f
        rw [load_eq_append_iff]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩; rw [lowCount_eq_sum, h.1, h1]
      have hs : ∑ j, Fin.append L₁ L₂ j = n := by
        rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; omega
      rw [load_mult_real n (m + m) (by omega) _ hs, load_mult_real x m hm L₁ h1,
        load_mult_real (n - x) m hm L₂ h2]
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hc : (n.choose x : ℝ) * x.factorial * (n - x).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx
      have hp1 : (0 : ℝ) < ∏ j, ((L₁ j).factorial : ℝ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
      have hp2 : (0 : ℝ) < ∏ j, ((L₂ j).factorial : ℝ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      have hpow : (m : ℝ) ^ n = (m : ℝ) ^ x * (m : ℝ) ^ (n - x) := by
        rw [← pow_add, Nat.add_sub_cancel' hx]
      rw [← hc]
      push_cast
      rw [show ((m : ℝ) + m) = 2 * m by ring, mul_pow, hpow]
      field_simp
    · have hz : uprob (fun h : Fin (n - x) → Fin m => load h = L₂) = 0 :=
        uprob_eq_zero fun h hh => h2 (by rw [← hh, sum_load])
      rw [hz, mul_zero]
      apply uprob_eq_zero
      rintro f ⟨hc, hl, hh⟩
      apply h2
      have := sum_low_high f
      rw [← lowCount_eq_sum, hc, hh] at this
      omega
  · have hz : uprob (fun g : Fin x → Fin m => load g = L₁) = 0 :=
      uprob_eq_zero fun g hg => h1 (by rw [← hg, sum_load])
    rw [hz, mul_zero, zero_mul]
    apply uprob_eq_zero
    rintro f ⟨hc, hl, -⟩
    apply h1
    rw [← hl, ← lowCount_eq_sum, hc]

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    uprob E ≤ uprob F := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω

lemma uprob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : uprob E ≤ 1 := by
  classical
  unfold uprob
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_univ _

lemma uprob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ uprob E := by
  classical
  unfold uprob; positivity

lemma mgf_sum {n B : ℕ} (j : Fin B) (t : ℝ) :
    ∑ f : Fin n → Fin B, Real.exp (t * load f j) = ((B : ℝ) + (Real.exp t - 1)) ^ n := by
  classical
  have h1 : ∀ f : Fin n → Fin B, Real.exp (t * load f j) =
      ∏ i, Real.exp (if f i = j then t else 0) := by
    intro f
    rw [← Real.exp_sum, load_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin B) => Real.exp (if b = j then t else 0))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : ∀ b : Fin B, Real.exp (if b = j then t else 0) =
      1 + if b = j then Real.exp t - 1 else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma tail_generic {n B : ℕ} (hB : 0 < B) (j : Fin B) (s a : ℝ) :
    uprob (fun f : Fin n → Fin B => s * a ≤ s * (load f j : ℝ))
      ≤ Real.exp (-(s * a)) * Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
  classical
  unfold uprob
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set S := (univ.filter fun f : Fin n → Fin B => s * a ≤ s * (load f j : ℝ))
  have hcard : (S.card : ℝ) * Real.exp (s * a) ≤ ((B : ℝ) + (Real.exp s - 1)) ^ n := by
    rw [← mgf_sum j s]
    calc (S.card : ℝ) * Real.exp (s * a) = ∑ f ∈ S, Real.exp (s * a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, Real.exp (s * load f j) := by
          refine Finset.sum_le_sum fun f hf => ?_
          simp only [S, mem_filter, mem_univ, true_and] at hf
          exact Real.exp_le_exp.2 hf
      _ ≤ ∑ f, Real.exp (s * load f j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le
  have hpos : (0 : ℝ) < (B : ℝ) + (Real.exp s - 1) := by
    have := Real.exp_pos s
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hy : (1 : ℝ) + (Real.exp s - 1) / B ≤ Real.exp ((Real.exp s - 1) / B) := by
    have := Real.add_one_le_exp ((Real.exp s - 1) / B); linarith
  have hy0 : (0 : ℝ) ≤ 1 + (Real.exp s - 1) / B := by
    rw [show (1 : ℝ) + (Real.exp s - 1) / B = ((B : ℝ) + (Real.exp s - 1)) / B by
      field_simp]
    positivity
  have hpow : ((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n
      ≤ Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
    rw [← div_pow, show ((B : ℝ) + (Real.exp s - 1)) / B = 1 + (Real.exp s - 1) / B by
      field_simp]
    calc (1 + (Real.exp s - 1) / B) ^ n ≤ (Real.exp ((Real.exp s - 1) / B)) ^ n :=
          pow_le_pow_left₀ hy0 hy n
      _ = Real.exp ((n : ℝ) / B * (Real.exp s - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hea := Real.exp_pos (s * a)
  push_cast
  have hS : (S.card : ℝ) ≤ Real.exp (-(s * a)) * ((B : ℝ) + (Real.exp s - 1)) ^ n := by
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hea]; exact hcard
  calc (S.card : ℝ) / (B : ℝ) ^ n
      ≤ Real.exp (-(s * a)) * ((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n :=
        div_le_div_of_nonneg_right hS (by positivity)
    _ = Real.exp (-(s * a)) * (((B : ℝ) + (Real.exp s - 1)) ^ n / (B : ℝ) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le

theorem chernoff_upper {n B : ℕ} (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (1 + δ) * ((n : ℝ) / B) ≤ (load f j : ℝ))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set L := Real.log (1 + δ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have heL : Real.exp L = 1 + δ := Real.exp_log (by linarith)
  refine (uprob_mono (F := fun f : Fin n → Fin B => L * ((1 + δ) * μ) ≤ L * (load f j : ℝ))
    fun f hf => mul_le_mul_of_nonneg_left hf hL0).trans ?_
  refine (tail_generic hB j L ((1 + δ) * μ)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, heL]
  have hlog : 2 * δ / (δ + 2) ≤ L := Real.le_log_one_add_of_nonneg hδ0
  have h3 : δ + δ ^ 2 / 3 ≤ (1 + δ) * (2 * δ / (δ + 2)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have key : δ - (1 + δ) * L ≤ -(δ ^ 2) / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + δ)]
  nlinarith [mul_le_mul_of_nonneg_left key hμ0]

lemma exp_neg_le_quad {δ : ℝ} (hδ : 0 ≤ δ) : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hq := Real.quadratic_le_exp_of_nonneg hδ
  have h1 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-δ)
  have hpq : 1 ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by nlinarith [sq_nonneg (δ ^ 2)]
  have hp0 : 0 ≤ 1 - δ + δ ^ 2 / 2 := by nlinarith [sq_nonneg (δ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hq hp0, mul_le_mul_of_nonneg_left hpq hp.le]

theorem chernoff_lower {n B : ℕ} (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (j : Fin B) :
    uprob (fun f : Fin n → Fin B => (load f j : ℝ) ≤ (1 - δ) * ((n : ℝ) / B))
        ≤ Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 2) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  refine (uprob_mono (F := fun f : Fin n → Fin B =>
      (-δ) * ((1 - δ) * μ) ≤ (-δ) * (load f j : ℝ))
    fun f hf => mul_le_mul_of_nonpos_left hf (by linarith)).trans ?_
  refine (tail_generic hB j (-δ) ((1 - δ) * μ)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have := exp_neg_le_quad hδ0
  nlinarith [mul_le_mul_of_nonneg_left this hμ0]

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ j, E j ω) ≤ ∑ j, uprob (E j) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ∃ j, E j ω) ⊆ univ.biUnion fun j => univ.filter (E j) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  have key : (univ.filter fun ω => ∃ j, E j ω).card ≤ ∑ j, (univ.filter (E j)).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have key' : ((univ.filter fun ω => ∃ j, E j ω).card : ℝ) ≤
      ∑ j, ((univ.filter (E j)).card : ℝ) := by exact_mod_cast key
  convert key' using 3
  all_goals first | rfl | (ext ω; simp)

lemma uprob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    uprob (fun ω => E ω ∨ F ω) ≤ uprob E + uprob F := by
  have := uprob_exists_le (fun (b : Bool) ω => if b then E ω else F ω)
  rw [Fintype.sum_bool] at this
  simp only [if_true, Bool.false_eq_true, if_false] at this
  refine le_trans (uprob_mono fun ω h => ?_) this
  rcases h with h | h
  · exact ⟨true, by simpa using h⟩
  · exact ⟨false, by simpa using h⟩

theorem max_load_real (n B : ℕ) (hB : 0 < B) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    uprob (fun f : Fin n → Fin B =>
        ∃ j, δ * ((n : ℝ) / B) < |(load f j : ℝ) - (n : ℝ) / B|)
      ≤ 2 * B * Real.exp (-(δ ^ 2) * ((n : ℝ) / B) / 3) := by
  set μ := (n : ℝ) / B with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have he : Real.exp (-(δ ^ 2) * μ / 2) ≤ Real.exp (-(δ ^ 2) * μ / 3) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ δ ^ 2 * μ := by positivity
    linarith
  calc uprob (fun f : Fin n → Fin B => ∃ j, δ * μ < |(load f j : ℝ) - μ|)
      ≤ uprob (fun f : Fin n → Fin B => ∃ j,
          (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ) := by
        apply uprob_mono
        rintro f ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rcases lt_abs.mp hj with h | h
        · left; linarith
        · right; linarith
    _ ≤ ∑ j : Fin B, uprob (fun f : Fin n → Fin B =>
          (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ) :=
        uprob_exists_le (fun j f => (1 + δ) * μ ≤ (load f j : ℝ) ∨ (load f j : ℝ) ≤ (1 - δ) * μ)
    _ ≤ ∑ _j : Fin B, 2 * Real.exp (-(δ ^ 2) * μ / 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (uprob_or_le _ _).trans ?_
        have h1 := chernoff_upper (n := n) hB δ hδ0 hδ1 j
        have h2 := chernoff_lower (n := n) hB δ hδ0 hδ1 j
        linarith
    _ = 2 * B * Real.exp (-(δ ^ 2) * μ / 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end OptBinsSol

namespace OptBinsSol

open Finset OptBins OblivCircuit

/-- deficiency Hall: if every set of balls `S` sees at least `|S| - s` bins, a Cuckoo
assignment with stash at most `s` exists -/
lemma validCuckoo_of_hall {n m s : ℕ} (u v : Fin n → Fin m)
    (h : ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s) :
    ValidCuckoo u v s := by
  classical
  let t : Fin n → Finset (Fin m ⊕ Fin s) := fun i =>
    insert (Sum.inl (u i)) (insert (Sum.inl (v i)) (univ.map Function.Embedding.inr))
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
    · subst hS; simp
    have hsub : ((S.image u ∪ S.image v).map Function.Embedding.inl) ∪
        (univ.map Function.Embedding.inr) ⊆ S.biUnion t := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_biUnion.mpr ⟨i0, hi0, by simp [t]⟩
    have hdisj : Disjoint ((S.image u ∪ S.image v).map Function.Embedding.inl)
        (univ.map Function.Embedding.inr : Finset (Fin m ⊕ Fin s)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        mem_univ, true_and] at hx hx'
      obtain ⟨b, -, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hx'
      cases hc
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_map, card_map, card_univ,
      Fintype.card_fin] at this
    exact (h S).trans this
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun i => (f i).getLeft?, ?_, ?_, ?_⟩
  · intro i
    show (f i).getLeft? = none ∨ (f i).getLeft? = some (u i) ∨ (f i).getLeft? = some (v i)
    have := hft i
    simp only [t, mem_insert, mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at this
    rcases this with h1 | h1 | ⟨c, h1⟩
    · right; left; rw [h1]; rfl
    · right; right; rw [h1]; rfl
    · left; rw [← h1]; rfl
  · intro i j hi hij
    simp only at hi hij
    apply hfinj
    cases hfi : f i with
    | inl b =>
      cases hfj : f j with
      | inl b' =>
        rw [hfi, hfj] at hij
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hij
        rw [hij]
      | inr c =>
        rw [hfi, hfj] at hij
        simp at hij
    | inr c =>
      rw [hfi] at hi
      simp at hi
  · have hsub : (univ.filter fun i => (f i).getLeft? = none).image f ⊆
        univ.map Function.Embedding.inr := by
      intro x hx
      simp only [mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inr_apply]
      cases hfi : f i with
      | inl b => rw [hfi] at hi; simp at hi
      | inr c => exact ⟨c, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, card_map, card_univ, Fintype.card_fin] at this
    convert this using 2

lemma exists_box_of_not_valid {n m s : ℕ} (u v : Fin n → Fin m) (h : ¬ ValidCuckoo u v s) :
    ∃ k ∈ Icc 1 n, ∃ K ∈ powersetCard k (univ : Finset (Fin m)),
      ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, u i ∈ K ∧ v i ∈ K := by
  classical
  have : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s :=
    fun hh => h (validCuckoo_of_hall u v hh)
  push Not at this
  obtain ⟨S, hS⟩ := this
  set K := S.image u ∪ S.image v with hKdef
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hSne
  have hK1 : 1 ≤ K.card :=
    Finset.card_pos.mpr ⟨u i0, mem_union_left _ (mem_image_of_mem u hi0)⟩
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := K.card + s + 1) (by omega)
  refine ⟨K.card, mem_Icc.mpr ⟨hK1, by omega⟩, K, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, T,
    mem_powersetCard.mpr ⟨subset_univ _, hT⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact mem_union_left _ (mem_image_of_mem u (hTS hi))
  · exact mem_union_right _ (mem_image_of_mem v (hTS hi))

lemma uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob; congr

lemma uprob_bex_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ x ∈ I, E x ω) ≤ ∑ x ∈ I, uprob (E x) := by
  rw [← Finset.sum_coe_sort I]
  refine le_trans (uprob_mono fun ω h => ?_) (uprob_exists_le (fun (x : I) => E x.1))
  obtain ⟨x, hx, h⟩ := h
  exact ⟨⟨x, hx⟩, h⟩

lemma box_count {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    ((univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K).card : ℝ) / (m : ℝ) ^ n
      = ((K.card : ℝ) / m) ^ T.card := by
  classical
  have h1 : (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) =
      Fintype.piFinset (fun i => if i ∈ T then K else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      have := hf i
      rwa [if_pos hi] at this
  rw [h1, Fintype.card_piFinset]
  push_cast
  rw [← Fin.prod_const n (m : ℝ), ← Finset.prod_div_distrib]
  have h2 : ∀ i : Fin n, ((if i ∈ T then K else univ).card : ℝ) / m =
      if i ∈ T then (K.card : ℝ) / m else 1 := by
    intro i
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    split_ifs
    · rfl
    · rw [card_univ, Fintype.card_fin, div_self hm']
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter]

lemma box_prob {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      = ((K.card : ℝ) / m) ^ (2 * T.card) := by
  classical
  rw [uprob_eq]
  have hP : (univ.filter fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K) =
      (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) ×ˢ
        (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨h1, h2⟩ i hi; exact ⟨h1 i hi, h2 i hi⟩
  rw [hP, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm 2, pow_mul, ← box_count hm T K]
  ring

lemma q_le : Real.exp (5 / 2) / 16 ≤ 4 / 5 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (5 / 2)
  have he0 := Real.exp_pos 1
  have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
  nlinarith

lemma term_bound {n m s k : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 16 * (n : ℝ) ≤ m := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < m := by linarith
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k m
  have hB : (n.choose (k + s + 1) : ℝ) ≤ (n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial :=
    Nat.choose_le_pow_div (k + s + 1) n
  have e1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hK0 k
  have e2 : (k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hK0 _
  have e3 : (k : ℝ) ^ (s + 1) ≤ (s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2) := by
    have := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) (s + 1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hMpow : ((16 : ℝ) * n) ^ (k + 2 * (s + 1)) ≤ (m : ℝ) ^ (k + 2 * (s + 1)) :=
    pow_le_pow_left₀ (by positivity) hM _
  have hcm : (0 : ℝ) ≤ m.choose k := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ n.choose (k + s + 1) := Nat.cast_nonneg _
  calc (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((m : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by gcongr
    _ = ((k : ℝ) ^ k / k.factorial) * ((k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * (k : ℝ) ^ (s + 1) * ((n : ℝ) ^ (k + s + 1) / (m : ℝ) ^ (k + 2 * (s + 1))) := by
        rw [div_pow, show 2 * (k + s + 1) = k + (k + s + 1) + (s + 1) by ring]
        have : (m : ℝ) ^ (k + (k + s + 1) + (s + 1)) = (m : ℝ) ^ k * (m : ℝ) ^ (k + 2 * (s + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        field_simp
        ring
    _ ≤ Real.exp k * Real.exp k * ((s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2))
          * ((n : ℝ) ^ (k + s + 1) / ((16 : ℝ) * n) ^ (k + 2 * (s + 1))) := by
        gcongr
    _ = ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
        have hexp : Real.exp k * Real.exp k * Real.exp ((k : ℝ) / 2) = Real.exp (5 / 2) ^ k := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        rw [div_pow, show (k + s + 1) = k + (s + 1) by ring]
        field_simp
        rw [← hexp]
        ring

lemma sum_bound {n m s : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    ∑ k ∈ Icc 1 n, (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set C := ((s + 1).factorial : ℝ) * 2 ^ (s + 1) /
    ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1)) with hC
  set q := Real.exp (5 / 2) / 16 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 4 / 5 := q_le
  have hC0 : 0 ≤ C := by positivity
  calc _ ≤ ∑ k ∈ Icc 1 n, C * q ^ k := Finset.sum_le_sum fun k _ => term_bound hn hm
    _ = C * ∑ k ∈ Ico 1 (n + 1), q ^ k := by rw [← Finset.mul_sum]; rfl
    _ ≤ C * (q ^ 1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 (by linarith)) hC0
    _ ≤ C * 4 := by
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [pow_one, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
        rw [hC, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h64 : (2 : ℝ) ^ (s + 1) * 32 ^ (s + 1) ≤ 16 ^ (s + 1) * 16 ^ (s + 1) := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hf : (0 : ℝ) ≤ (s + 1).factorial := Nat.cast_nonneg _
        have hn' : (0 : ℝ) ≤ (n : ℝ) ^ (s + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h64 (mul_nonneg hf hn')]

theorem cuckoo_real (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  refine le_trans ?_ (sum_bound (s := s) hn hm)
  refine le_trans (uprob_mono fun uv h => exists_box_of_not_valid uv.1 uv.2 h) ?_
  refine le_trans (uprob_bex_le _ _) (Finset.sum_le_sum fun k _ => ?_)
  refine le_trans (uprob_bex_le _ _) ?_
  have : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      ≤ (n.choose (k + s + 1) : ℝ) * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by
    intro K hK
    rw [mem_powersetCard] at hK
    refine le_trans (uprob_bex_le _ _) ?_
    rw [Finset.sum_congr rfl fun T hT => box_prob hm0 T K]
    rw [Finset.sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2, hK.2]]
    rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum this) ?_
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end OptBinsSol

open OblivCircuit OptBins in
theorem solution (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) :=
  OptBinsSol.cuckoo_real n m s hn hm
