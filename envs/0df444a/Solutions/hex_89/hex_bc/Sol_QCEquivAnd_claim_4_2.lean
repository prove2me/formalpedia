-- Prove2me | solution 1 for QCEquivAnd.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:45:32.893066+00:00
-- url     : https://prove2.me/submissions/6a51304f-1e9a-4417-8b34-b1f8b5120e6e

import Mathlib
import Definitions.hex_61.hex_dd.Def_QCEquivAnd_Lift
import Definitions.hex_4d.hex_99.Def_QCEquivAnd_Fourier

open QCEquivAnd
open Finset

namespace C42Q

section fourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the sign of a bit -/
def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma sg_sum : ∑ b : Bool, sg b = 0 := by simp [sg]

lemma chi_eq (S : Finset ι) (x : Cube ι) : chi S x = ∏ i ∈ S, sg (x i) := rfl

lemma chi_univ (S : Finset ι) (x : Cube ι) :
    chi S x = ∏ i, (if i ∈ S then sg (x i) else 1) := by
  rw [chi_eq, Finset.prod_ite_mem, Finset.univ_inter]

/-- orthogonality of characters -/
lemma orth (S T : Finset ι) :
    ∑ x : Cube ι, chi S x * chi T x = if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp only [chi_univ, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (if i ∈ S then sg b else 1) * (if i ∈ T then sg b else 1))]
  have hterm : ∀ i : ι, ∑ b : Bool, (if i ∈ S then sg b else 1) * (if i ∈ T then sg b else 1) =
      if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, sg]
    all_goals norm_num
  simp only [hterm]
  by_cases hST : S = T
  · subst hST
    simp [Finset.prod_const, Finset.card_univ]
  · rw [if_neg hST]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra h
      push_neg at h
      exact hST (Finset.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- the kernel `Σ_S χ_S(y) χ_S(x)` -/
lemma kernel (x y : Cube ι) :
    ∑ S : Finset ι, chi S y * chi S x = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ S : Finset ι, chi S y * chi S x = ∏ i ∈ S, (sg (y i) * sg (x i)) := by
    intro S; rw [chi_eq, chi_eq, Finset.prod_mul_distrib]
  simp only [h1]
  have h2 := Fintype.prod_add (fun i => sg (y i) * sg (x i)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h2
  rw [← h2]
  have hterm : ∀ i, sg (y i) * sg (x i) + 1 = if x i = y i then 2 else 0 := by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [sg] <;> norm_num
  simp only [hterm]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push_neg at h
      exact hxy (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Fourier inversion -/
lemma inversion (h : Cube ι → ℝ) (x : Cube ι) :
    h x = ∑ S : Finset ι, QCEquivAnd.fourierCoeff h S * chi S x := by
  simp only [QCEquivAnd.fourierCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ y : Cube ι, ∑ S : Finset ι, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (h y * chi S y) * chi S x =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * h y * ∑ S : Finset ι, chi S y * chi S x := by
    intro y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  simp only [this, kernel]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  field_simp

/-- Parseval -/
lemma parseval (h : Cube ι → ℝ) :
    ∑ S : Finset ι, QCEquivAnd.fourierCoeff h S ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : Cube ι, h x ^ 2 := by
  have h1 : ∀ S, QCEquivAnd.fourierCoeff h S ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : Cube ι, h x * (QCEquivAnd.fourierCoeff h S * chi S x) := by
    intro S
    have hS : QCEquivAnd.fourierCoeff h S =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : Cube ι, h x * chi S x := rfl
    rw [sq]
    nth_rewrite 2 [hS]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, ← inversion h x, sq]

/-- coefficients of a character expansion -/
lemma coeff_expansion {α : Type*} (s : Finset α) (c : α → ℝ) (φ : α → Finset ι) (T : Finset ι) :
    QCEquivAnd.fourierCoeff (fun x => ∑ a ∈ s, c a * chi (φ a) x) T =
      ∑ a ∈ s, c a * (if φ a = T then 1 else 0) := by
  unfold QCEquivAnd.fourierCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have : ∑ x : Cube ι, c a * chi (φ a) x * chi T x = c a * ∑ x : Cube ι, chi (φ a) x * chi T x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [this, orth]
  split_ifs
  · field_simp
  · simp

/-- a function that ignores coordinate `j` has no Fourier weight on sets containing `j` -/
lemma coeff_ignore (h : Cube ι → ℝ) (j : ι)
    (hj : ∀ x : Cube ι, h (Function.update x j (!x j)) = h x) (S : Finset ι) (hS : j ∈ S) :
    QCEquivAnd.fourierCoeff h S = 0 := by
  unfold QCEquivAnd.fourierCoeff
  set e : Cube ι ≃ Cube ι :=
    { toFun := fun x => Function.update x j (!x j)
      invFun := fun x => Function.update x j (!x j)
      left_inv := fun x => by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      right_inv := fun x => by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update_of_ne hi] } with he
  have hchi : ∀ x : Cube ι, chi S (e x) = - chi S x := by
    intro x
    simp only [chi_eq, he, Equiv.coe_fn_mk]
    rw [← Finset.mul_prod_erase S _ hS, ← Finset.mul_prod_erase S _ hS]
    have h2 : ∏ i ∈ S.erase j, sg (Function.update x j (!x j) i) = ∏ i ∈ S.erase j, sg (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h2, Function.update_self]
    cases x j <;> simp [sg]
  have hsum : ∑ x : Cube ι, h x * chi S x = - ∑ x : Cube ι, h x * chi S x := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hchi, show e x = Function.update x j (!x j) from rfl, hj]
    ring
  have : ∑ x : Cube ι, h x * chi S x = 0 := by linarith
  rw [this, mul_zero]

/-- averaging a character over the coordinates in `M` -/
lemma expect_chi (M T : Finset ι) (x : Cube ι) :
    expectOver M (chi T) x = if Disjoint T M then chi T x else 0 := by
  unfold expectOver
  by_cases hTM : Disjoint T M
  · rw [if_pos hTM]
    have : ∀ U ∈ M.powerset, chi T (fun i => if i ∈ M then decide (i ∈ U) else x i) = chi T x := by
      intro U _
      simp only [chi_eq]
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Finset.disjoint_left.mp hTM hi)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    field_simp
  · rw [if_neg hTM]
    obtain ⟨j, hjT, hjM⟩ : ∃ j, j ∈ T ∧ j ∈ M := by
      rw [Finset.not_disjoint_iff] at hTM
      exact hTM
    have hM : M = insert j (M.erase j) := (Finset.insert_erase hjM).symm
    have hj' : j ∉ M.erase j := Finset.notMem_erase j M
    have hzero : ∑ U ∈ M.powerset, chi T (fun i => if i ∈ M then decide (i ∈ U) else x i) = 0 := by
      rw [hM, Finset.sum_powerset_insert hj']
      rw [← hM, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro U hU
      rw [Finset.mem_powerset] at hU
      have hjU : j ∉ U := fun h => hj' (hU h)
      simp only [chi_eq]
      rw [← Finset.mul_prod_erase T _ hjT, ← Finset.mul_prod_erase T _ hjT]
      have hrest : ∏ i ∈ T.erase j, sg (if i ∈ M then decide (i ∈ insert j U) else x i) =
          ∏ i ∈ T.erase j, sg (if i ∈ M then decide (i ∈ U) else x i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [Finset.mem_insert, hij]
      rw [hrest, if_pos hjM, if_pos hjM]
      simp [hjU, sg]
    rw [hzero, mul_zero]

/-- `expectOver` is linear -/
lemma expect_sum {α : Type*} (M : Finset ι) (s : Finset α) (c : α → ℝ) (F : α → Cube ι → ℝ)
    (x : Cube ι) :
    expectOver M (fun y => ∑ a ∈ s, c a * F a y) x = ∑ a ∈ s, c a * expectOver M (F a) x := by
  unfold expectOver
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  ring

end fourier

section comb

lemma count_supersets {α : Type*} [DecidableEq α] (V S : Finset α) (m : ℕ) (hSV : S ⊆ V)
    (hSm : S.card ≤ m) :
    ((V.powersetCard m).filter (fun B => S ⊆ B)).card = (V.card - S.card).choose (m - S.card) := by
  rw [← Finset.card_sdiff_of_subset hSV, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun B => B \ S) (fun C => C ∪ S)
  · intro B hB
    rw [Finset.mem_coe] at hB ⊢
    simp only [mem_filter, mem_powersetCard] at hB
    obtain ⟨⟨hBV, hBc⟩, hSB⟩ := hB
    simp only [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hBV le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hSB, hBc]
  · intro C hC
    rw [Finset.mem_coe] at hC ⊢
    simp only [mem_powersetCard] at hC
    obtain ⟨hCV, hCc⟩ := hC
    have hdisj : Disjoint C S := by
      rw [Finset.disjoint_left]
      intro a haC haS
      have := hCV haC
      rw [mem_sdiff] at this
      exact this.2 haS
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨Finset.union_subset (hCV.trans sdiff_subset) hSV, ?_⟩, subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hCc]
    omega
  · intro B hB
    rw [Finset.mem_coe] at hB
    simp only [mem_filter, mem_powersetCard] at hB
    exact Finset.sdiff_union_of_subset hB.2
  · intro C hC
    rw [Finset.mem_coe] at hC
    simp only [mem_powersetCard] at hC
    have hdisj : Disjoint C S := by
      rw [Finset.disjoint_left]
      intro a haC haS
      have := hC.1 haC
      rw [mem_sdiff] at this
      exact this.2 haS
    exact Finset.union_sdiff_cancel_right hdisj

lemma desc_ineq (m d : ℕ) (hmd : m ≤ d) :
    ∀ t, t ≤ m → (m.descFactorial t : ℝ) * (d : ℝ) ^ t ≤ (d.descFactorial t : ℝ) * (m : ℝ) ^ t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast [show t ≤ m by omega, show t ≤ d by omega]
    have h1 : ((m : ℝ) - t) * d ≤ ((d : ℝ) - t) * m := by
      have : (t : ℝ) * m ≤ t * d := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hmd
      nlinarith
    have h2 : (0 : ℝ) ≤ ((m : ℝ) - t) * d := by
      apply mul_nonneg _ (by positivity)
      have : (t : ℝ) ≤ m := by exact_mod_cast (show t ≤ m by omega)
      linarith
    have h3 : (0 : ℝ) ≤ (m.descFactorial t : ℝ) * (d : ℝ) ^ t := by positivity
    calc ((m : ℝ) - t) * (m.descFactorial t : ℝ) * (d : ℝ) ^ (t + 1)
        = (((m : ℝ) - t) * d) * ((m.descFactorial t : ℝ) * (d : ℝ) ^ t) := by ring
      _ ≤ (((d : ℝ) - t) * m) * ((d.descFactorial t : ℝ) * (m : ℝ) ^ t) :=
          mul_le_mul h1 ih' h3 (le_trans h2 h1)
      _ = ((d : ℝ) - t) * (d.descFactorial t : ℝ) * (m : ℝ) ^ (t + 1) := by ring

lemma ratio_le (m d t : ℕ) (htm : t ≤ m) (hmd : m ≤ d) (hd : 0 < d) :
    ((d - t).choose (m - t) : ℝ) / (d.choose m : ℝ) ≤ ((m : ℝ) / d) ^ t := by
  have hdm : (0 : ℝ) < d.choose m := by exact_mod_cast Nat.choose_pos hmd
  have hdt : (0 : ℝ) < d.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hcm := Nat.choose_mul (n := d) (k := m) (s := t) htm
  have hcmR : (d.choose m : ℝ) * (m.choose t) = (d.choose t) * ((d - t).choose (m - t)) := by
    exact_mod_cast hcm
  have heq : ((d - t).choose (m - t) : ℝ) / (d.choose m : ℝ) = (m.choose t : ℝ) / (d.choose t) := by
    rw [div_eq_div_iff hdm.ne' hdt.ne']
    linarith
  rw [heq, div_pow, div_le_div_iff₀ hdt (by positivity)]
  have hdesc := desc_ineq m d hmd t htm
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  push_cast at hdesc
  have hf : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  nlinarith

lemma choose_le_exp (d t : ℕ) (ht : 1 ≤ t) :
    (d.choose t : ℝ) ≤ (Real.exp 1 * d / t) ^ t := by
  have h1 : (d.choose t : ℝ) ≤ (d : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t d
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : (t : ℝ) ^ t / t.factorial ≤ Real.exp t := Real.pow_div_factorial_le_exp (t : ℝ) htpos.le t
  have hf : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have h3 : (1 : ℝ) / t.factorial ≤ Real.exp t / (t : ℝ) ^ t := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    linarith
  calc (d.choose t : ℝ) ≤ (d : ℝ) ^ t / t.factorial := h1
    _ = (d : ℝ) ^ t * (1 / t.factorial) := by ring
    _ ≤ (d : ℝ) ^ t * (Real.exp t / (t : ℝ) ^ t) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * d / t) ^ t := by
        rw [div_pow, mul_pow, ← Real.exp_one_pow]
        field_simp

lemma level_le (p : ℝ) (hp : 0 ≤ p) (d t : ℕ) :
    Real.sqrt (d.choose t : ℝ) * p ^ t ≤ claim42Term p d t := by
  unfold claim42Term
  split_ifs with ht
  · subst ht; simp
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    rw [mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul, show t * 2 = 2 * t by ring, pow_mul, Real.sq_sqrt (by positivity)]
    exact choose_le_exp d t ht1

lemma geom_bound (p : ℝ) (hp : 0 ≤ p) (d k m : ℕ) (hk : 4 * Real.exp 1 * p ^ 2 * d ≤ k) :
    ∑ t ∈ Finset.Icc k m, claim42Term p d t ≤ (2 : ℝ) ^ ((1 : ℤ) - k) := by
  have hterm : ∀ t ∈ Finset.Icc k m, claim42Term p d t ≤ (1 / 2 : ℝ) ^ t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    unfold claim42Term
    split_ifs with h0
    · subst h0; simp
    · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      apply pow_le_pow_left₀ (by positivity)
      have hkt : (k : ℝ) ≤ t := by exact_mod_cast ht.1
      have hsq : (p * Real.sqrt (Real.exp 1 * d / t)) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [show p ^ 2 * (Real.exp 1 * d / t) = (4 * Real.exp 1 * p ^ 2 * d) / (4 * t) by
          field_simp]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have hz : (2 : ℝ) ^ ((1 : ℤ) - k) = 2 * (1 / 2 : ℝ) ^ k := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, one_div_pow]
    field_simp
  rw [hz]
  by_cases hkm : k ≤ m
  · have hIcc : Finset.Icc k m = Finset.Ico k (m + 1) := rfl
    rw [hIcc, geom_sum_Ico (by norm_num) (by omega)]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have h2 : ((1 / 2 : ℝ) ^ (m + 1) - (1 / 2) ^ k) / (1 / 2 - 1) =
        2 * ((1 / 2 : ℝ) ^ k - (1 / 2) ^ (m + 1)) := by
      field_simp
      ring
    rw [h2]
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

end comb

section perrho

/-- the embedding of the `x`-variables -/
def inlE {n : ℕ} : Fin n ↪ Fin n ⊕ Fin n := ⟨Sum.inl, Sum.inl_injective⟩

lemma chi_inl {n : ℕ} (S' : Finset (Fin n)) (z : Cube (Fin n ⊕ Fin n)) :
    chi S' (fun i => z (Sum.inl i)) = chi (S'.map inlE) z := by
  simp [chi, Finset.prod_map, inlE]

/-- the per-restriction bound: only the star `x`-variables carry Fourier weight -/
lemma per_rho {n : ℕ} (V : Finset (Fin n)) (g : Cube (Fin n) → Bool)
    (ρ : LRestriction (Fin n ⊕ Fin n)) (k : ℕ)
    (hinl : ∀ i, i ∈ V → (ρ (Sum.inl i) = LSym.star ∨ ρ (Sum.inl i) = LSym.mask))
    (hinl_out : ∀ i, i ∉ V → ρ (Sum.inl i) = LSym.one) :
    l1MassAbove (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) k ≤
      ∑ S' ∈ (univ.filter (fun i => ρ (Sum.inl i) = LSym.star)).powerset.filter
          (fun S' => k ≤ S'.card),
        |QCEquivAnd.fourierCoeff
          (fun x : Cube (Fin n) => boolFn g (fun i => if i ∈ V then x i else true)) S'| := by
  set A := univ.filter (fun i => ρ (Sum.inl i) = LSym.star) with hA
  set G : Cube (Fin n) → ℝ := fun x => boolFn g (fun i => if i ∈ V then x i else true) with hG
  have hres : ∀ z, restrictL ρ (boolFn (xOnly g)) z = G (fun i => z (Sum.inl i)) := by
    intro z
    simp only [restrictL, restrictFn, boolFn, xOnly, hG]
    congr 2
    funext i
    simp only [Restriction.fill, LRestriction.toRestr]
    by_cases hi : i ∈ V
    · rcases hinl i hi with h | h <;> simp [h, hi]
    · simp [hinl_out i hi, hi]
  have hexp : restrictL ρ (boolFn (xOnly g)) =
      fun z => ∑ S' : Finset (Fin n), QCEquivAnd.fourierCoeff G S' * chi (S'.map inlE) z := by
    funext z
    rw [hres, inversion G]
    simp only [chi_inl]
  set c' : Finset (Fin n) → ℝ := fun S' =>
    if Disjoint (S'.map inlE) ρ.masked then QCEquivAnd.fourierCoeff G S' else 0 with hc'
  have hF : expectOver ρ.masked (restrictL ρ (boolFn (xOnly g))) =
      fun z => ∑ S' : Finset (Fin n), c' S' * chi (S'.map inlE) z := by
    funext z
    rw [hexp, expect_sum]
    apply Finset.sum_congr rfl
    intro S' _
    rw [expect_chi]
    simp only [hc']
    split_ifs <;> simp
  have hcoef : ∀ T, QCEquivAnd.fourierCoeff (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) T =
      ∑ S' : Finset (Fin n), c' S' * (if S'.map inlE = T then 1 else 0) := by
    intro T
    rw [hF, coeff_expansion]
  -- `G` ignores the coordinates outside `V`
  have hGign : ∀ S' : Finset (Fin n), ¬ S' ⊆ V → QCEquivAnd.fourierCoeff G S' = 0 := by
    intro S' hS'
    obtain ⟨j, hjS, hjV⟩ := Finset.not_subset.mp hS'
    apply coeff_ignore G j _ S' hjS
    intro x
    simp only [hG]
    congr 2
    funext i
    by_cases hi : i ∈ V
    · have hij : i ≠ j := fun h => hjV (h ▸ hi)
      simp [hi, Function.update_of_ne hij]
    · simp [hi]
  have hc'bound : ∀ S', |c' S'| ≤ if S' ⊆ A then |QCEquivAnd.fourierCoeff G S'| else 0 := by
    intro S'
    by_cases hSA : S' ⊆ A
    · rw [if_pos hSA]
      simp only [hc']
      split_ifs <;> simp
    · rw [if_neg hSA]
      by_cases hSV : S' ⊆ V
      · obtain ⟨j, hjS, hjA⟩ := Finset.not_subset.mp hSA
        have hjV := hSV hjS
        have hmask : ρ (Sum.inl j) = LSym.mask := by
          rcases hinl j hjV with h | h
          · exfalso; apply hjA; simp [hA, h]
          · exact h
        have hnd : ¬ Disjoint (S'.map inlE) ρ.masked := by
          rw [Finset.not_disjoint_iff]
          refine ⟨Sum.inl j, ?_, ?_⟩
          · simp [inlE, hjS]
          · simp [LRestriction.masked, hmask]
        simp [hc', hnd]
      · simp [hc', hGign S' hSV]
  unfold l1MassAbove
  calc ∑ T ∈ univ.filter (fun T : Finset (Fin n ⊕ Fin n) => k ≤ T.card),
        |QCEquivAnd.fourierCoeff (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) T|
      ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin n ⊕ Fin n) => k ≤ T.card),
          ∑ S' : Finset (Fin n), |c' S'| * (if S'.map inlE = T then 1 else 0) := by
        apply Finset.sum_le_sum
        intro T _
        rw [hcoef]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro S' _
        rw [abs_mul]
        split_ifs <;> simp
    _ = ∑ S' : Finset (Fin n), |c' S'| *
          ∑ T ∈ univ.filter (fun T : Finset (Fin n ⊕ Fin n) => k ≤ T.card),
            (if S'.map inlE = T then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S' _
        rw [Finset.mul_sum]
    _ = ∑ S' : Finset (Fin n), |c' S'| * (if k ≤ S'.card then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro S' _
        rw [Finset.sum_ite_eq]
        simp [Finset.card_map]
    _ ≤ ∑ S' : Finset (Fin n), (if S' ⊆ A then |QCEquivAnd.fourierCoeff G S'| else 0) *
          (if k ≤ S'.card then 1 else 0) := by
        apply Finset.sum_le_sum
        intro S' _
        apply mul_le_mul_of_nonneg_right (hc'bound S')
        split_ifs <;> norm_num
    _ = _ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S' => S' ⊆ A ∧ k ≤ S'.card)]
        have h2 : ∑ S' ∈ univ.filter (fun S' => ¬ (S' ⊆ A ∧ k ≤ S'.card)),
            (if S' ⊆ A then |QCEquivAnd.fourierCoeff G S'| else 0) *
              (if k ≤ S'.card then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro S' hS'
          rw [mem_filter] at hS'
          by_cases h1 : S' ⊆ A
          · have h2 : ¬ k ≤ S'.card := fun h => hS'.2 ⟨h1, h⟩
            simp [h2]
          · simp [h1]
        rw [h2, add_zero]
        have hset : univ.filter (fun S' : Finset (Fin n) => S' ⊆ A ∧ k ≤ S'.card) =
            A.powerset.filter (fun S' => k ≤ S'.card) := by
          ext S'
          simp
        rw [hset]
        apply Finset.sum_congr rfl
        intro S' hS'
        simp only [mem_filter, mem_powerset] at hS'
        rw [if_pos hS'.1, if_pos hS'.2, mul_one]

end perrho

end C42Q


open C42Q in
theorem solution {n d : ℕ} (f : Cube (Fin n) → Bool) (D : Finset (Restriction (Fin n)))
    (hD : IsSemiAdaptiveTree d D) (hmax : IsMaxDegTree (toPoly (boolFn f)) D)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : (m : ℝ) = p * d)
    (g : Cube (Fin n) → Bool) (k : ℕ) :
    upExpect D m (fun ρ => l1MassAbove (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) k)
        ≤ ∑ t ∈ Finset.Icc k m, claim42Term p d t ∧
    (4 * Real.exp 1 * p ^ 2 * d ≤ k →
      upExpect D m (fun ρ => l1MassAbove (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) k)
        ≤ (2 : ℝ) ^ ((1 : ℤ) - k)) := by
  obtain ⟨hcard, V, hVcard, hout, huniq⟩ := hD
  -- the core variables are `V`
  have hcore : ∀ i, i ∈ coreVars D ↔ i ∈ V := by
    intro i
    simp only [coreVars, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨σ, hσD, hσi⟩
      by_contra hi
      exact hout σ hσD i hi hσi
    · intro hi
      obtain ⟨σ, ⟨hσD, hσV⟩, -⟩ := huniq V subset_rfl
      refine ⟨σ, hσD, ?_⟩
      rw [hσV i hi]
      simp [starAssign, hi]
  -- on `V`, every member of the tree is `∗` or `0`
  have hval : ∀ ρf ∈ D, ∀ i ∈ V, ρf i = none ∨ ρf i = some false := by
    set D' := D.filter (fun σ => ∀ i ∈ V, σ i = none ∨ σ i = some false) with hD'
    have hsurj : V.powerset.card ≤ D'.card := by
      apply Finset.card_le_card_of_surjOn (fun σ => V.filter (fun i => σ i = none))
      intro A hA
      rw [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hA
      obtain ⟨σ, ⟨hσD, hσV⟩, -⟩ := huniq A hA
      refine ⟨σ, ?_, ?_⟩
      · rw [coe_filter, Set.mem_setOf_eq]
        refine ⟨hσD, fun i hi => ?_⟩
        rw [hσV i hi]
        unfold starAssign
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · ext i
        simp only [mem_filter]
        constructor
        · rintro ⟨hi, hσi⟩
          rw [hσV i hi] at hσi
          unfold starAssign at hσi
          split_ifs at hσi with hiA
          · exact hiA
        · intro hiA
          refine ⟨hA hiA, ?_⟩
          rw [hσV i (hA hiA)]
          simp [starAssign, hiA]
    have hsub : D' ⊆ D := filter_subset _ _
    have hcardle : D.card ≤ D'.card := by
      rw [hcard, ← hVcard, ← card_powerset]
      exact hsurj
    have heq : D' = D := eq_of_subset_of_card_le hsub hcardle
    intro ρf hρfD
    have hmem : ρf ∈ D' := by rw [heq]; exact hρfD
    rw [hD', mem_filter] at hmem
    exact hmem.2
  set G : Cube (Fin n) → ℝ := fun x => boolFn g (fun i => if i ∈ V then x i else true) with hG
  set Aof : LRestriction (Fin n ⊕ Fin n) → Finset (Fin n) :=
    fun ρ => univ.filter (fun i => ρ (Sum.inl i) = LSym.star) with hAof
  have hliftinl : ∀ ρf i, liftR D ρf (Sum.inl i) =
      if i ∈ V then (if ρf i = none then LSym.star else LSym.mask) else LSym.one := by
    intro ρf i
    show (if i ∈ coreVars D then (if ρf i = none then LSym.star else LSym.mask) else LSym.one) = _
    by_cases hi : i ∈ V
    · rw [if_pos ((hcore i).mpr hi), if_pos hi]
    · rw [if_neg (fun h => hi ((hcore i).mp h)), if_neg hi]
  have hliftinr : ∀ ρf i, liftR D ρf (Sum.inr i) ≠ LSym.star := by
    intro ρf i
    show (if i ∈ coreVars D then (if ρf i = none then LSym.one else LSym.zero)
      else (if ρf i = some true then LSym.one else LSym.zero)) ≠ LSym.star
    split_ifs <;> simp
  have hAof_lift : ∀ ρf, Aof (liftR D ρf) = V.filter (fun i => ρf i = none) := by
    intro ρf
    ext i
    simp only [hAof, mem_filter, mem_univ, true_and, hliftinl]
    by_cases hi : i ∈ V
    · by_cases hn : ρf i = none <;> simp [hi, hn]
    · simp [hi]
  have hstars : ∀ ρf, (liftR D ρf).stars.card = (Aof (liftR D ρf)).card := by
    intro ρf
    have : (liftR D ρf).stars = (Aof (liftR D ρf)).map inlE := by
      ext v
      rcases v with i | i
      · simp [LRestriction.stars, hAof, inlE]
      · simp only [LRestriction.stars, mem_filter, mem_univ, true_and, mem_map, inlE,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h; exact absurd h (hliftinr ρf i)
        · rintro ⟨j, -, hj⟩; exact absurd hj (by simp)
    rw [this, card_map]
  set U := upSupport D m with hU
  set Φ : LRestriction (Fin n ⊕ Fin n) → ℝ :=
    fun ρ => l1MassAbove (expectOver ρ.masked (restrictL ρ (boolFn (xOnly g)))) k with hΦ
  have hper : ∀ ρ ∈ U, Φ ρ ≤ ∑ S' ∈ (Aof ρ).powerset.filter (fun S' => k ≤ S'.card),
      |QCEquivAnd.fourierCoeff G S'| := by
    intro ρ hρ
    obtain ⟨ρf, hρfD, rfl⟩ := mem_image.mp (mem_filter.mp hρ).1
    apply per_rho V g (liftR D ρf) k
    · intro i hi
      rw [hliftinl, if_pos hi]
      split_ifs <;> simp
    · intro i hi
      rw [hliftinl, if_neg hi]
  -- the star sets of `U` are exactly the `m`-subsets of `V`
  have hmaps : Set.MapsTo Aof U (V.powersetCard m) := by
    intro ρ hρ
    rw [Finset.mem_coe] at hρ ⊢
    obtain ⟨hρL, hρm⟩ := mem_filter.mp hρ
    obtain ⟨ρf, hρfD, rfl⟩ := mem_image.mp hρL
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · rw [hAof_lift]; exact filter_subset _ _
    · rw [← hstars]; exact hρm
  have hagree : ∀ ρf ∈ D, ∀ i ∈ V, ρf i = starAssign (Aof (liftR D ρf)) i := by
    intro ρf hρfD i hi
    rw [hAof_lift]
    rcases hval ρf hρfD i hi with h | h
    · simp [starAssign, h, hi]
    · simp [starAssign, h]
  have hinj : Set.InjOn Aof U := by
    intro ρ1 hρ1 ρ2 hρ2 h12
    rw [Finset.mem_coe] at hρ1 hρ2
    obtain ⟨ρf1, hρf1D, rfl⟩ := mem_image.mp (mem_filter.mp hρ1).1
    obtain ⟨ρf2, hρf2D, rfl⟩ := mem_image.mp (mem_filter.mp hρ2).1
    have hA1 : Aof (liftR D ρf1) ⊆ V := by rw [hAof_lift]; exact filter_subset _ _
    obtain ⟨σ, -, hσu⟩ := huniq (Aof (liftR D ρf1)) hA1
    have e1 := hσu ρf1 ⟨hρf1D, hagree ρf1 hρf1D⟩
    have e2 := hσu ρf2 ⟨hρf2D, fun i hi => by rw [hagree ρf2 hρf2D i hi, ← h12]⟩
    rw [e1, e2]
  have hsurj : Set.SurjOn Aof U (V.powersetCard m) := by
    intro B hB
    rw [Finset.mem_coe, mem_powersetCard] at hB
    obtain ⟨σ, ⟨hσD, hσV⟩, -⟩ := huniq B hB.1
    have hAσ : Aof (liftR D σ) = B := by
      rw [hAof_lift]
      ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨hi, hσi⟩
        rw [hσV i hi] at hσi
        unfold starAssign at hσi
        split_ifs at hσi with hiB
        · exact hiB
      · intro hiB
        refine ⟨hB.1 hiB, ?_⟩
        rw [hσV i (hB.1 hiB)]
        simp [starAssign, hiB]
    refine ⟨liftR D σ, ?_, hAσ⟩
    rw [Finset.mem_coe, hU, upSupport, mem_filter]
    refine ⟨mem_image_of_mem _ hσD, ?_⟩
    rw [hstars, hAσ, hB.2]
  have hcardU : U.card = d.choose m := by
    rw [← hVcard, ← card_powersetCard]
    exact Finset.card_nbij Aof hmaps hinj hsurj
  have hmd : m ≤ d := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (m : ℝ) ≤ d := by rw [hm]; nlinarith
    exact_mod_cast this
  -- level-`t` Fourier mass of `G` (Cauchy–Schwarz and Parseval)
  have hG01 : ∀ x, G x ^ 2 ≤ 1 := by
    intro x
    simp only [hG, boolFn, bit]
    split_ifs <;> norm_num
  have hpars : ∑ S' : Finset (Fin n), QCEquivAnd.fourierCoeff G S' ^ 2 ≤ 1 := by
    rw [parseval]
    have hsum : ∑ x : Cube (Fin n), G x ^ 2 ≤ ∑ x : Cube (Fin n), (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => hG01 x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2 ^ Fintype.card (Fin n) := by
      simp [Cube, Fintype.card_fun]
    rw [hc] at hsum
    have h2 : (0 : ℝ) < 2 ^ Fintype.card (Fin n) := by positivity
    rw [inv_mul_le_iff₀ h2, mul_one]
    exact hsum
  have hlevel : ∀ t, ∑ S' ∈ V.powersetCard t, |QCEquivAnd.fourierCoeff G S'| ≤
      Real.sqrt (d.choose t : ℝ) := by
    intro t
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (V.powersetCard t) (fun _ => (1 : ℝ))
      (fun S' => |QCEquivAnd.fourierCoeff G S'|)
    simp only [one_mul, one_pow, Finset.sum_const, card_powersetCard, hVcard, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hsub : ∑ S' ∈ V.powersetCard t, QCEquivAnd.fourierCoeff G S' ^ 2 ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun S' _ _ => sq_nonneg _)) hpars
    apply Real.le_sqrt_of_sq_le
    calc (∑ S' ∈ V.powersetCard t, |QCEquivAnd.fourierCoeff G S'|) ^ 2
        ≤ (d.choose t : ℝ) * ∑ S' ∈ V.powersetCard t, QCEquivAnd.fourierCoeff G S' ^ 2 := hcs
      _ ≤ (d.choose t : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = d.choose t := mul_one _
  -- the probability that a fixed `S'` survives as a set of stars
  have hratio : ∀ S' ∈ V.powerset, ((d.choose m : ℝ))⁻¹ *
      (((V.powersetCard m).filter (fun B => S' ⊆ B)).card : ℝ) ≤
        if S'.card ≤ m then p ^ S'.card else 0 := by
    intro S' hS'
    rw [mem_powerset] at hS'
    have hdm : (0 : ℝ) < d.choose m := by exact_mod_cast Nat.choose_pos hmd
    split_ifs with htm
    · rw [count_supersets V S' m hS' htm, hVcard, ← div_eq_inv_mul]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · have hm0 : m = 0 := by omega
        have ht0 : S'.card = 0 := by omega
        rw [hd, hm0, ht0]
        simp
      · have hp : (m : ℝ) / d = p := by
          rw [hm]; field_simp
        rw [← hp]
        exact ratio_le m d S'.card htm hmd hd
    · have hempty : (V.powersetCard m).filter (fun B => S' ⊆ B) = ∅ := by
        apply Finset.filter_false_of_mem
        intro B hB hSB
        rw [mem_powersetCard] at hB
        have := card_le_card hSB
        omega
      rw [hempty, card_empty]
      simp
  have hmain : upExpect D m Φ ≤ ∑ t ∈ Finset.Icc k m, Real.sqrt (d.choose t : ℝ) * p ^ t := by
    have hstart : upExpect D m Φ = (U.card : ℝ)⁻¹ * ∑ ρ ∈ U, Φ ρ := rfl
    rw [hstart]
    calc (U.card : ℝ)⁻¹ * ∑ ρ ∈ U, Φ ρ
        ≤ (U.card : ℝ)⁻¹ * ∑ ρ ∈ U, ∑ S' ∈ (Aof ρ).powerset.filter (fun S' => k ≤ S'.card),
            |QCEquivAnd.fourierCoeff G S'| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (by positivity)
      _ = (d.choose m : ℝ)⁻¹ * ∑ B ∈ V.powersetCard m,
            ∑ S' ∈ B.powerset.filter (fun S' => k ≤ S'.card), |QCEquivAnd.fourierCoeff G S'| := by
          rw [hcardU]
          congr 1
          exact Finset.sum_nbij (g := fun B => ∑ S' ∈ B.powerset.filter (fun S' => k ≤ S'.card),
              |QCEquivAnd.fourierCoeff G S'|) Aof
            (fun a ha => Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr ha))) hinj hsurj
            (fun _ _ => rfl)
      _ = ∑ S' ∈ V.powerset.filter (fun S' => k ≤ S'.card), |QCEquivAnd.fourierCoeff G S'| *
            (((d.choose m : ℝ))⁻¹ * (((V.powersetCard m).filter (fun B => S' ⊆ B)).card : ℝ)) := by
          rw [Finset.sum_comm' (t' := V.powerset.filter (fun S' => k ≤ S'.card))
            (s' := fun S' => (V.powersetCard m).filter (fun B => S' ⊆ B))]
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S' _
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          · intro B S'
            simp only [mem_filter, mem_powerset, mem_powersetCard]
            constructor
            · rintro ⟨⟨hBV, hBc⟩, hSB, hk⟩
              exact ⟨⟨⟨hBV, hBc⟩, hSB⟩, hSB.trans hBV, hk⟩
            · rintro ⟨⟨⟨hBV, hBc⟩, hSB⟩, -, hk⟩
              exact ⟨⟨hBV, hBc⟩, hSB, hk⟩
      _ ≤ ∑ S' ∈ V.powerset.filter (fun S' => k ≤ S'.card), |QCEquivAnd.fourierCoeff G S'| *
            (if S'.card ≤ m then p ^ S'.card else 0) := by
          apply Finset.sum_le_sum
          intro S' hS'
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact hratio S' (mem_filter.mp hS').1
      _ = ∑ t ∈ Finset.Icc k m, ∑ S' ∈ V.powersetCard t, |QCEquivAnd.fourierCoeff G S'| * p ^ t := by
          have h1 : ∑ S' ∈ V.powerset.filter (fun S' => k ≤ S'.card),
              |QCEquivAnd.fourierCoeff G S'| * (if S'.card ≤ m then p ^ S'.card else 0) =
              ∑ S' ∈ V.powerset.filter (fun S' => k ≤ S'.card ∧ S'.card ≤ m),
                |QCEquivAnd.fourierCoeff G S'| * p ^ S'.card := by
            simp only [mul_ite, mul_zero]
            rw [← Finset.sum_filter, Finset.filter_filter]
          rw [h1]
          rw [Finset.sum_comm' (t' := V.powerset.filter (fun S' => k ≤ S'.card ∧ S'.card ≤ m))
            (s' := fun S' => {S'.card})]
          · apply Finset.sum_congr rfl
            intro S' _
            rw [Finset.sum_singleton]
          · intro t S'
            simp only [mem_powersetCard, mem_Icc, mem_filter, mem_powerset, mem_singleton]
            constructor
            · rintro ⟨⟨hkt, htm⟩, hSV, hc⟩
              subst hc
              exact ⟨rfl, hSV, hkt, htm⟩
            · rintro ⟨rfl, hSV, hkt, htm⟩
              exact ⟨⟨hkt, htm⟩, hSV, rfl⟩
      _ = ∑ t ∈ Finset.Icc k m, (∑ S' ∈ V.powersetCard t, |QCEquivAnd.fourierCoeff G S'|) * p ^ t := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
      _ ≤ ∑ t ∈ Finset.Icc k m, Real.sqrt (d.choose t : ℝ) * p ^ t := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_right (hlevel t) (by positivity)
  have hfin : ∑ t ∈ Finset.Icc k m, Real.sqrt (d.choose t : ℝ) * p ^ t ≤
      ∑ t ∈ Finset.Icc k m, claim42Term p d t :=
    Finset.sum_le_sum fun t _ => level_le p hp0.le d t
  refine ⟨le_trans hmain hfin, fun hk => ?_⟩
  exact le_trans hmain (le_trans hfin (geom_bound p hp0.le d k m hk))
