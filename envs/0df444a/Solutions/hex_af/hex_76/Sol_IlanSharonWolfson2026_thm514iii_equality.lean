-- Prove2me | solution 1 for IlanSharonWolfson2026.thm514iii_equality
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:40:11.285093+00:00
-- url     : https://prove2.me/submissions/d58fdec6-6bff-4288-9d20-ea0b1b9f4df2

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem lemma303' {K : ℕ} (hK : 1 ≤ K) (g : ℕ) (m : ℤ) :
    (K : ℤ) ∣ (g : ℤ) * m ↔ (d0 K g : ℤ) ∣ m := by
  unfold d0
  have hd : 0 < Nat.gcd K g := Nat.gcd_pos_of_pos_left g (by omega)
  obtain ⟨K', hK'⟩ := Nat.gcd_dvd_left K g
  obtain ⟨g', hg'⟩ := Nat.gcd_dvd_right K g
  have hcop : Nat.Coprime (K / Nat.gcd K g) (g / Nat.gcd K g) := Nat.coprime_div_gcd_div_gcd hd
  have e1 : K / Nat.gcd K g = K' := Nat.div_eq_of_eq_mul_right hd hK'
  have e2 : g / Nat.gcd K g = g' := Nat.div_eq_of_eq_mul_right hd hg'
  rw [e1, e2] at hcop
  rw [e1]
  have hd0 : ((Nat.gcd K g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hKc : (K : ℤ) = (Nat.gcd K g : ℤ) * (K' : ℤ) := by exact_mod_cast hK'
  have hgc : (g : ℤ) = (Nat.gcd K g : ℤ) * (g' : ℤ) := by exact_mod_cast hg'
  rw [hKc, hgc, mul_assoc, mul_dvd_mul_iff_left hd0]
  have hco : IsCoprime (K' : ℤ) (g' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  constructor
  · intro h
    exact hco.dvd_of_dvd_mul_left h
  · intro h
    exact Dvd.dvd.mul_left h _

theorem lemma302' {K : ℕ} (hK : 1 ≤ K) (μ : ℤ) :
    survival K μ = if (K : ℤ) ∣ μ then 1 else 0 := by
  have hK0 : (K : ℂ) ≠ 0 := by
    have : 0 < K := by omega
    exact_mod_cast this.ne'
  unfold survival
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (a * μ) / K) =
      Complex.exp (2 * Real.pi * Complex.I * μ / K) ^ a := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  split_ifs with hdiv
  · obtain ⟨m, rfl⟩ := hdiv
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((K * m : ℤ) : ℂ) / K) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      push_cast
      field_simp
    rw [h1]
    simp [hK0]
  · have hne : Complex.exp (2 * Real.pi * Complex.I * μ / K) ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdiv
      refine ⟨n, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (μ : ℂ) = (K : ℂ) * n := by
        field_simp at hn
        linear_combination hn
      exact_mod_cast h2
    have hK1 : Complex.exp (2 * Real.pi * Complex.I * μ / K) ^ K = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨μ, ?_⟩
      field_simp
    rw [geom_sum_eq hne, hK1]
    simp

end IlanSharonWolfson2026.Dev

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026 Complex Matrix Finset

/-! ### Basis strings: valid configurations and the number of excited carriers -/

def allT (g : ℕ) : Fin g → Bool := fun _ => true

def allF (g : ℕ) : Fin g → Bool := fun _ => false

lemma allF_ne_allT {g : ℕ} (hg : 1 ≤ g) : allF g ≠ allT g := by
  intro h
  have := congrFun h ⟨0, hg⟩
  simp [allF, allT] at this

/-- Every carrier is `|0…0⟩` or `|1…1⟩`. -/
def Valid {t g : ℕ} (x : Config t g) : Prop := ∀ c, x c = allF g ∨ x c = allT g

/-- The number of carriers in state `|1…1⟩`. -/
def num {t g : ℕ} (x : Config t g) : ℕ := (univ.filter (fun c => x c = allT g)).card

lemma num_le {t g : ℕ} (x : Config t g) : num x ≤ t := by
  unfold num
  exact (card_filter_le _ _).trans (by simp)

lemma carrier_allF (g : ℕ) (φ : ℝ) : carrier g φ (allF g) = 1 / Real.sqrt 2 := by
  unfold carrier allF
  rw [if_pos rfl]

lemma carrier_allT {g : ℕ} (hg : 1 ≤ g) (φ : ℝ) :
    carrier g φ (allT g) = exp (φ * I) / Real.sqrt 2 := by
  have h : ¬ (allT g = fun _ => false) := (allF_ne_allT hg).symm
  have h' : allT g = fun _ => true := rfl
  unfold carrier
  rw [if_neg h, if_pos h']

lemma carrier_other {g : ℕ} (φ : ℝ) {y : Fin g → Bool} (h1 : y ≠ allF g) (h2 : y ≠ allT g) :
    carrier g φ y = 0 := by
  have h1' : ¬ (y = fun _ => false) := h1
  have h2' : ¬ (y = fun _ => true) := h2
  unfold carrier
  rw [if_neg h1', if_neg h2']

lemma copies_valid {t g : ℕ} (hg : 1 ≤ g) (φ : ℝ) {x : Config t g} (hx : Valid x) :
    copies t g φ x = (1 / (Real.sqrt 2 : ℂ)) ^ t * exp (φ * I) ^ num x := by
  unfold copies num
  have h : ∀ c ∈ (univ : Finset (Fin t)), carrier g φ (x c) =
      (1 / (Real.sqrt 2 : ℂ)) * (if x c = allT g then exp (φ * I) else 1) := by
    intro c _
    rcases hx c with h | h
    · rw [h, carrier_allF, if_neg (allF_ne_allT hg), mul_one]
    · rw [h, carrier_allT hg, if_pos rfl]
      ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

lemma copies_invalid {t g : ℕ} (φ : ℝ) {x : Config t g} (hx : ¬ Valid x) :
    copies t g φ x = 0 := by
  unfold Valid at hx
  rw [not_forall] at hx
  obtain ⟨c, hc⟩ := hx
  rw [not_or] at hc
  unfold copies
  exact Finset.prod_eq_zero (mem_univ c) (carrier_other φ hc.1 hc.2)

/-- The diagonal entry of the key operator at a basis string. -/
noncomputable def kd (t g : ℕ) (α : ℝ) (x : Config t g) : ℂ :=
  ∏ c, ∏ i, if x c i then exp (α * I) else 1

lemma kd_valid {t g : ℕ} (hg : 1 ≤ g) (α : ℝ) {x : Config t g} (hx : Valid x) :
    kd t g α x = exp (g * α * I) ^ num x := by
  unfold kd num
  have h : ∀ c ∈ (univ : Finset (Fin t)), (∏ i, if x c i then exp (α * I) else (1 : ℂ)) =
      if x c = allT g then exp (g * α * I) else 1 := by
    intro c _
    rcases hx c with h | h
    · rw [h, if_neg (allF_ne_allT hg)]
      simp [allF]
    · rw [h, if_pos rfl]
      have h1 : ∀ i : Fin g, (if allT g i then exp (α * I) else (1 : ℂ)) = exp (α * I) :=
        fun i => by simp [allT]
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
  rw [Finset.prod_congr rfl h, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-! ### Matrix entries of the eavesdropper's state -/

lemma sigmaKey_apply {M : ℕ} (p α : Fin M → ℝ) (t g : ℕ) (φ : ℝ) (x y : Config t g) :
    sigmaKey p α t g φ x y = ∑ k, (p k : ℂ) *
      (kd t g (α k) x * (copies t g φ x * star (copies t g φ y)) * star (kd t g (α k) y)) := by
  unfold sigmaKey keyOp pureState
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.vecMulVec_apply]
  rfl

/-- The mixed moments `∑_k p_k z_k^a \bar z_k^b`. -/
noncomputable def Mm {M : ℕ} (p α : Fin M → ℝ) (g a b : ℕ) : ℂ :=
  ∑ k, (p k : ℂ) * exp (g * α k * I) ^ a * star (exp (g * α k * I)) ^ b

lemma sigmaKey_valid {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g) (φ : ℝ)
    {x y : Config t g} (hx : Valid x) (hy : Valid y) :
    sigmaKey p α t g φ x y = (1 / 2 : ℂ) ^ t *
      (exp (φ * I) ^ num x * star (exp (φ * I)) ^ num y) * Mm p α g (num x) (num y) := by
  rw [sigmaKey_apply, copies_valid hg φ hx, copies_valid hg φ hy]
  unfold Mm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [kd_valid hg _ hx, kd_valid hg _ hy]
  have hs : star ((1 / (Real.sqrt 2 : ℂ)) ^ t * exp (φ * I) ^ num y) =
      (1 / (Real.sqrt 2 : ℂ)) ^ t * star (exp (φ * I)) ^ num y := by
    rw [star_mul', star_pow, star_pow]
    congr 2
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
  have h2 : (1 / (Real.sqrt 2 : ℂ)) ^ t * (1 / (Real.sqrt 2 : ℂ)) ^ t = (1 / 2 : ℂ) ^ t := by
    rw [← mul_pow]
    congr 1
    rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hs, star_pow, ← h2]
  ring

lemma sigmaKey_invalid {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (φ : ℝ) {x y : Config t g}
    (h : ¬ Valid x ∨ ¬ Valid y) : sigmaKey p α t g φ x y = 0 := by
  rw [sigmaKey_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases h with h | h
  · rw [copies_invalid φ h]; simp
  · rw [copies_invalid φ h]; simp

/-! ### Mixed moments and ordinary moments -/

lemma star_exp_mul_self (r : ℝ) : star (exp ((r : ℂ) * I)) * exp ((r : ℂ) * I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  simp

lemma zunit (g : ℕ) (a : ℝ) :
    star (exp ((g : ℂ) * (a : ℂ) * I)) * exp ((g : ℂ) * (a : ℂ) * I) = 1 := by
  have h := star_exp_mul_self ((g : ℝ) * a)
  push_cast at h
  exact h

lemma Mm_zero_right {M : ℕ} (p α : Fin M → ℝ) (g a : ℕ) : Mm p α g a 0 = moment p α g a := by
  unfold Mm moment
  simp

lemma Mm_succ_succ {M : ℕ} (p α : Fin M → ℝ) (g a b : ℕ) :
    Mm p α g (a + 1) (b + 1) = Mm p α g a b := by
  unfold Mm
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := zunit g (α k)
  rw [pow_succ, pow_succ]
  linear_combination ((p k : ℂ) * exp (g * α k * I) ^ a * star (exp (g * α k * I)) ^ b) * h

lemma Mm_of_le {M : ℕ} (p α : Fin M → ℝ) (g : ℕ) : ∀ {a b : ℕ}, b ≤ a →
    Mm p α g a b = moment p α g (a - b) := by
  intro a b
  induction b generalizing a with
  | zero => intro _; simp [Mm_zero_right]
  | succ b ih =>
    intro h
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [Mm_succ_succ, ih (by omega)]
    congr 1
    omega

lemma Mm_star {M : ℕ} (p α : Fin M → ℝ) (g a b : ℕ) : star (Mm p α g a b) = Mm p α g b a := by
  unfold Mm
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul', star_mul', star_pow, star_pow, star_star, Complex.star_def, Complex.conj_ofReal]
  ring

lemma Mm_eq_zero {M : ℕ} (p α : Fin M → ℝ) (g : ℕ) {t : ℕ}
    (hmom : ∀ q : ℕ, 1 ≤ q → q ≤ t → moment p α g q = 0) {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t)
    (hab : a ≠ b) : Mm p α g a b = 0 := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [← Mm_star, Mm_of_le p α g h.le, hmom _ (by omega) (by omega), star_zero]
  · rw [Mm_of_le p α g h.le, hmom _ (by omega) (by omega)]

/-! ### Test configurations -/

/-- The first `q` carriers are `|1…1⟩`, the others `|0…0⟩`. -/
def cfg (t g q : ℕ) : Config t g := fun c => if (c : ℕ) < q then allT g else allF g

lemma cfg_valid (t g q : ℕ) : Valid (cfg t g q) := fun c => by
  unfold cfg
  split_ifs <;> simp

lemma cfg_num {t g q : ℕ} (hg : 1 ≤ g) (hq : q ≤ t) : num (cfg t g q) = q := by
  unfold num
  have h0 : ∀ c : Fin t, cfg t g q c = allT g ↔ (c : ℕ) < q := by
    intro c
    unfold cfg
    by_cases h : (c : ℕ) < q
    · simp [h]
    · simp [h, allF_ne_allT hg]
  rw [Finset.filter_congr (fun c _ => h0 c), Fin.card_filter_val_lt]
  omega

lemma phase_cancel (ψ : ℝ) (n : ℕ) : exp (ψ * I) ^ n * star (exp (ψ * I)) ^ n = 1 := by
  rw [← mul_pow, mul_comm, star_exp_mul_self, one_pow]

/-! ### Theorem 5.1.4 (i): hiding is the vanishing of the first `t` moments -/

theorem thm514i' {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g) :
    Hides p α t g ↔ ∀ q : ℕ, 1 ≤ q → q ≤ t → moment p α g q = 0 := by
  constructor
  · intro h q hq1 hqt
    have hq0 : (q : ℂ) ≠ 0 := by
      have : 0 < q := by omega
      exact_mod_cast this.ne'
    have e := congrFun (congrFun (h (Real.pi / q) 0) (cfg t g q)) (cfg t g 0)
    rw [sigmaKey_valid p α hg _ (cfg_valid _ _ _) (cfg_valid _ _ _),
      sigmaKey_valid p α hg _ (cfg_valid _ _ _) (cfg_valid _ _ _), cfg_num hg hqt,
      cfg_num hg (Nat.zero_le _), Mm_zero_right] at e
    have h1 : exp (((Real.pi / q : ℝ) : ℂ) * I) ^ q = -1 := by
      rw [← Complex.exp_nat_mul]
      have : (q : ℂ) * (((Real.pi / q : ℝ) : ℂ) * I) = Real.pi * I := by
        push_cast
        field_simp
      rw [this, Complex.exp_pi_mul_I]
    have h2 : exp (((0 : ℝ) : ℂ) * I) ^ q = 1 := by simp
    rw [h1, h2] at e
    simp only [pow_zero] at e
    have h3 : ((1 / 2 : ℂ) ^ t) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4 : (1 / 2 : ℂ) ^ t * (2 * moment p α g q) = 0 := by
      linear_combination (-1 : ℂ) * e
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h h3
    · simpa using h
  · intro hmom φ θ
    ext x y
    by_cases hxy : Valid x ∧ Valid y
    · obtain ⟨hx, hy⟩ := hxy
      rw [sigmaKey_valid p α hg _ hx hy, sigmaKey_valid p α hg _ hx hy]
      by_cases hab : num x = num y
      · rw [hab, phase_cancel, phase_cancel]
      · rw [Mm_eq_zero p α g hmom (num_le x) (num_le y) hab, mul_zero, mul_zero]
    · have h' : ¬ Valid x ∨ ¬ Valid y := not_and_or.mp hxy
      rw [sigmaKey_invalid p α φ h', sigmaKey_invalid p α θ h']

end IlanSharonWolfson2026.Dev

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026 Complex Matrix Finset


lemma phase_ge (ψ : ℝ) {a b : ℕ} (h : b ≤ a) :
    exp (ψ * I) ^ a * star (exp (ψ * I)) ^ b = exp (ψ * I) ^ (a - b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_right_comm, phase_cancel, one_mul, Nat.add_sub_cancel_left]

lemma phase_le (ψ : ℝ) {a b : ℕ} (h : a ≤ b) :
    exp (ψ * I) ^ a * star (exp (ψ * I)) ^ b = star (exp (ψ * I) ^ (b - a)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc, phase_cancel, one_mul, Nat.add_sub_cancel_left, star_pow]

lemma sigmaKey_eq_iff {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g) (φ θ : ℝ) :
    sigmaKey p α t g φ = sigmaKey p α t g θ ↔
      ∀ q : ℕ, 1 ≤ q → q ≤ t → moment p α g q = 0 ∨ exp (φ * I) ^ q = exp (θ * I) ^ q := by
  constructor
  · intro h q hq1 hqt
    have e := congrFun (congrFun h (cfg t g q)) (cfg t g 0)
    rw [sigmaKey_valid p α hg _ (cfg_valid _ _ _) (cfg_valid _ _ _),
      sigmaKey_valid p α hg _ (cfg_valid _ _ _) (cfg_valid _ _ _), cfg_num hg hqt,
      cfg_num hg (Nat.zero_le _), Mm_zero_right] at e
    simp only [pow_zero, mul_one] at e
    have h3 : ((1 / 2 : ℂ) ^ t) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4 : (1 / 2 : ℂ) ^ t * ((exp (φ * I) ^ q - exp (θ * I) ^ q) * moment p α g q) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h h3
    · rcases mul_eq_zero.mp h with h | h
      · right; exact sub_eq_zero.mp h
      · left; exact h
  · intro hmom
    ext x y
    by_cases hxy : Valid x ∧ Valid y
    · obtain ⟨hx, hy⟩ := hxy
      rw [sigmaKey_valid p α hg _ hx hy, sigmaKey_valid p α hg _ hx hy]
      have hxt := num_le x
      have hyt := num_le y
      rcases Nat.lt_trichotomy (num x) (num y) with hab | hab | hab
      · rw [phase_le φ hab.le, phase_le θ hab.le, ← Mm_star, Mm_of_le p α g hab.le]
        rcases hmom (num y - num x) (by omega) (by omega) with h | h
        · rw [h, star_zero, mul_zero, mul_zero]
        · rw [h]
      · rw [hab, phase_cancel, phase_cancel]
      · rw [phase_ge φ hab.le, phase_ge θ hab.le, Mm_of_le p α g hab.le]
        rcases hmom (num x - num y) (by omega) (by omega) with h | h
        · rw [h, mul_zero, mul_zero]
        · rw [h]
    · have h' : ¬ Valid x ∨ ¬ Valid y := not_and_or.mp hxy
      rw [sigmaKey_invalid p α φ h', sigmaKey_invalid p α θ h']


lemma cyc_pow {K : ℕ} (g q : ℕ) (a : ℕ) :
    exp ((g : ℂ) * ((2 * Real.pi * (a : ℝ) / (K : ℝ) : ℝ) : ℂ) * I) ^ q =
      exp (2 * Real.pi * I * ((a : ℂ) * (((g : ℤ) * (q : ℤ) : ℤ) : ℂ)) / K) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma moment_cyc {K : ℕ} (hK : 1 ≤ K) (g q : ℕ) :
    moment (fun _ : Fin K => 1 / (K : ℝ)) (fun a => 2 * Real.pi * a / K) g q =
      if d0 K g ∣ q then 1 else 0 := by
  have h1 : moment (fun _ : Fin K => 1 / (K : ℝ)) (fun a => 2 * Real.pi * a / K) g q =
      survival K ((g : ℤ) * (q : ℤ)) := by
    unfold moment survival
    simp only [cyc_pow]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun a : ℕ => exp (2 * Real.pi * I * ((a : ℂ) * (((g : ℤ) * (q : ℤ) : ℤ) : ℂ)) / K)) K]
    push_cast
    rfl
  rw [h1, lemma302' hK]
  have h2 : (K : ℤ) ∣ (g : ℤ) * (q : ℤ) ↔ d0 K g ∣ q := by
    rw [lemma303' hK g q, Int.natCast_dvd_natCast]
  simp only [h2]

lemma d0_pos {K : ℕ} (hK : 1 ≤ K) (g : ℕ) : 1 ≤ d0 K g := by
  unfold d0
  exact Nat.div_pos (Nat.gcd_le_left g (by omega)) (Nat.gcd_pos_of_pos_left g (by omega))

lemma exp_d0 (d : ℕ) (ψ : ℝ) : exp ((d : ℂ) * ψ * I) = exp (ψ * I) ^ d := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

end IlanSharonWolfson2026.Dev

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026 Complex Matrix Finset


lemma Mm_diag {M : ℕ} (p α : Fin M → ℝ) (g q : ℕ) (hsum : ∑ k, p k = 1) : Mm p α g q q = 1 := by
  rw [Mm_of_le p α g le_rfl, Nat.sub_self]
  unfold moment
  simp only [pow_zero, mul_one]
  rw [← Complex.ofReal_sum, hsum]
  simp

/-- The Fejér-type identity: `∑_k p_k |Q(z_k)|² = t + 1` for `Q(z) = ∑_{q ≤ t} (\bar w z)^q`,
whenever the moments of orders `1..t` vanish and `|w| = 1`. -/
lemma fejer_identity {M : ℕ} (p α : Fin M → ℝ) (g t : ℕ) (hsum : ∑ k, p k = 1)
    (hmom : ∀ q : ℕ, 1 ≤ q → q ≤ t → moment p α g q = 0) (w : ℂ) (hw : star w * w = 1) :
    ∑ k, (p k : ℂ) * ((∑ q ∈ range (t + 1), (star w * exp (g * α k * I)) ^ q) *
      star (∑ q ∈ range (t + 1), (star w * exp (g * α k * I)) ^ q)) = (t : ℂ) + 1 := by
  have h1 : ∀ k : Fin M, (p k : ℂ) * ((∑ q ∈ range (t + 1), (star w * exp (g * α k * I)) ^ q) *
      star (∑ q ∈ range (t + 1), (star w * exp (g * α k * I)) ^ q)) =
      ∑ q ∈ range (t + 1), ∑ q' ∈ range (t + 1), (star w ^ q * w ^ q') *
        ((p k : ℂ) * exp (g * α k * I) ^ q * star (exp (g * α k * I)) ^ q') := by
    intro k
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [star_pow, star_mul', star_star, mul_pow, mul_pow]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ q ∈ range (t + 1), ∑ k : Fin M, ∑ q' ∈ range (t + 1), (star w ^ q * w ^ q') *
        ((p k : ℂ) * exp (g * α k * I) ^ q * star (exp (g * α k * I)) ^ q') = 1 := by
    intro q hq
    rw [Finset.sum_comm]
    have h3 : ∀ q' ∈ range (t + 1), ∑ k : Fin M, (star w ^ q * w ^ q') *
        ((p k : ℂ) * exp (g * α k * I) ^ q * star (exp (g * α k * I)) ^ q') =
        (star w ^ q * w ^ q') * Mm p α g q q' := by
      intro q' _
      rw [← Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl h3, Finset.sum_eq_single q]
    · rw [Mm_diag p α g q hsum, mul_one, ← mul_pow, hw, one_pow]
    · intro q' hq' hne
      have hq1 := Finset.mem_range.mp hq
      have hq2 := Finset.mem_range.mp hq'
      rw [Mm_eq_zero p α g hmom (by omega) (by omega) (Ne.symm hne), mul_zero]
    · intro h; exact absurd hq h
  rw [Finset.sum_congr rfl h2]
  simp

theorem thm514iii_weight' {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) (k0 : Fin M) :
    ∑ k ∈ Finset.univ.filter (fun k => Complex.exp (g * α k * Complex.I) =
      Complex.exp (g * α k0 * Complex.I)), p k ≤ 1 / (t + 1) := by
  have hmom := (thm514i' p α hg).mp h
  have hw : star (exp (g * α k0 * I)) * exp (g * α k0 * I) = 1 := zunit g (α k0)
  have key := fejer_identity p α g t hsum hmom (exp (g * α k0 * I)) hw
  simp only [Complex.star_def, Complex.mul_conj] at key
  have keyR : ∑ k, p k * Complex.normSq
      (∑ q ∈ range (t + 1), ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k * I)) ^ q) =
      (t : ℝ) + 1 := by
    exact_mod_cast key
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hW : (∑ k ∈ Finset.univ.filter (fun k => Complex.exp (g * α k * Complex.I) =
      Complex.exp (g * α k0 * Complex.I)), p k) * ((t : ℝ) + 1) ^ 2 ≤ (t : ℝ) + 1 := by
    refine le_trans ?_ (le_of_eq keyR)
    rw [Finset.sum_mul]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun k => Complex.exp (g * α k * Complex.I) =
        Complex.exp (g * α k0 * Complex.I)) Finset.univ)
      (fun k _ _ => mul_nonneg (hp k) (Complex.normSq_nonneg _)))
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
    congr 1
    have hw' : (starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k0 * I) = 1 := hw
    simp only [hw', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [show ((t + 1 : ℕ) : ℂ) = (((t : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
    ring
  rw [le_div_iff₀ ht0]
  have h2 : (∑ k ∈ Finset.univ.filter (fun k => Complex.exp (g * α k * Complex.I) =
      Complex.exp (g * α k0 * Complex.I)), p k) * ((t : ℝ) + 1) * ((t : ℝ) + 1) ≤
      1 * ((t : ℝ) + 1) := by
    calc _ = (∑ k ∈ Finset.univ.filter (fun k => Complex.exp (g * α k * Complex.I) =
          Complex.exp (g * α k0 * Complex.I)), p k) * ((t : ℝ) + 1) ^ 2 := by ring
      _ ≤ (t : ℝ) + 1 := hW
      _ = 1 * ((t : ℝ) + 1) := by ring
  exact le_of_mul_le_mul_right h2 ht0

lemma p_le {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) (k0 : Fin M) :
    p k0 ≤ 1 / ((t : ℝ) + 1) := by
  refine le_trans ?_ (thm514iii_weight' p α hg hp hsum h k0)
  exact Finset.single_le_sum (f := p) (fun k _ => hp k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem thm514iii_count' {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) :
    t + 1 ≤ ((Finset.univ.filter (fun k => p k ≠ 0)).image
      (fun k => Complex.exp (g * α k * Complex.I))).card := by
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => p k ≠ 0), p k = 1 := by
    rw [Finset.sum_filter_ne_zero, hsum]
  have h2 := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun k => p k ≠ 0))
    (t := (Finset.univ.filter (fun k => p k ≠ 0)).image
      (fun k => Complex.exp (g * α k * Complex.I)))
    (g := fun k => Complex.exp (g * α k * Complex.I))
    (fun k hk => Finset.mem_image_of_mem _ hk) p
  rw [h1] at h2
  have h3 : ∀ v ∈ (Finset.univ.filter (fun k => p k ≠ 0)).image
      (fun k => Complex.exp (g * α k * Complex.I)),
      ∑ k ∈ (Finset.univ.filter (fun k => p k ≠ 0)).filter
        (fun k => Complex.exp (g * α k * Complex.I) = v), p k ≤ 1 / ((t : ℝ) + 1) := by
    intro v hv
    obtain ⟨k0, _, rfl⟩ := Finset.mem_image.mp hv
    refine le_trans ?_ (thm514iii_weight' p α hg hp hsum h k0)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hp k)
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  have h4 := Finset.sum_le_sum h3
  rw [h2, Finset.sum_const, nsmul_eq_mul] at h4
  have h5 : (t : ℝ) + 1 ≤ (((Finset.univ.filter (fun k => p k ≠ 0)).image
      (fun k => Complex.exp (g * α k * Complex.I))).card : ℝ) := by
    rw [mul_one_div, le_div_iff₀ ht0] at h4
    linarith
  exact_mod_cast h5

end IlanSharonWolfson2026.Dev

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026 Complex Matrix Finset

/-! ### The equality case of the entropy bound of Theorem 5.1.4 (iii) -/

lemma fejer_real {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g) (hsum : ∑ k, p k = 1)
    (h : Hides p α t g) (k0 : Fin M) :
    ∑ k, p k * Complex.normSq
      (∑ q ∈ range (t + 1), ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k * I)) ^ q) =
      (t : ℝ) + 1 := by
  have hmom := (thm514i' p α hg).mp h
  have hw : star (exp (g * α k0 * I)) * exp (g * α k0 * I) = 1 := zunit g (α k0)
  have key := fejer_identity p α g t hsum hmom (exp (g * α k0 * I)) hw
  simp only [Complex.star_def, Complex.mul_conj] at key
  exact_mod_cast key

lemma root_of_unity_form (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : u ^ n = 1) :
    ∃ j < n, u = exp (2 * Real.pi * I * (j / n)) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hu
    exact zero_ne_one hu
  have hmem : Units.mk0 u hu0 ∈ rootsOfUnity n ℂ := by
    rw [_root_.mem_rootsOfUnity]
    ext
    simpa using hu
  obtain ⟨j, hj, e⟩ := (Complex.mem_rootsOfUnity n _).mp hmem
  exact ⟨j, hj, by simpa using e.symm⟩

theorem thm514iii_equality' {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) :
    entropy p = Real.logb 2 (t + 1) ↔
      ∃ S : Finset (Fin M), S.card = t + 1 ∧
        (∀ k, p k = if k ∈ S then 1 / ((t : ℝ) + 1) else 0) ∧
        ∃ β : ℝ, S.image (fun k => Complex.exp (g * α k * Complex.I)) =
          (Finset.range (t + 1)).image
            (fun j : ℕ => Complex.exp (((β + 2 * Real.pi * j / (t + 1) : ℝ) : ℂ) * Complex.I)) := by
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  constructor
  · intro hent
    -- every weight is `0` or `1/(t+1)`
    have hA : ∀ k, p k = 0 ∨ p k = 1 / ((t : ℝ) + 1) := by
      have h1 : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ -(p k * Real.logb 2 (p k)) - p k * Real.logb 2 ((t : ℝ) + 1) := by
        intro k _
        rcases (hp k).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hle := p_le p α hg hp hsum h k
          have h2 : Real.logb 2 (p k) ≤ Real.logb 2 (1 / ((t : ℝ) + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) h0 hle
          rw [one_div, Real.logb_inv] at h2
          nlinarith
      have h2 : ∑ k, (-(p k * Real.logb 2 (p k)) - p k * Real.logb 2 ((t : ℝ) + 1)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        unfold entropy at hent
        rw [hent]
        ring
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2
      intro k
      rcases (hp k).eq_or_lt with h0 | h0
      · left; exact h0.symm
      · right
        have e := h3 k (Finset.mem_univ k)
        have e2 : Real.logb 2 (p k) = Real.logb 2 (1 / ((t : ℝ) + 1)) := by
          rw [one_div, Real.logb_inv]
          have e3 : p k * (Real.logb 2 (p k) + Real.logb 2 ((t : ℝ) + 1)) = 0 := by linarith
          rcases mul_eq_zero.mp e3 with h4 | h4
          · exact absurd h4 h0.ne'
          · linarith
        exact Real.logb_injOn_pos (by norm_num) (Set.mem_Ioi.mpr h0)
          (Set.mem_Ioi.mpr (by positivity)) e2
    obtain ⟨S, hSe⟩ : ∃ S : Finset (Fin M), S = Finset.univ.filter (fun k => p k ≠ 0) := ⟨_, rfl⟩
    have hS : ∀ k, k ∈ S ↔ p k ≠ 0 := by
      intro k
      rw [hSe]
      simp
    have hpS : ∀ k, p k = if k ∈ S then 1 / ((t : ℝ) + 1) else 0 := by
      intro k
      by_cases hk : p k = 0
      · rw [if_neg (fun hmem => (hS k).mp hmem hk), hk]
      · rw [if_pos ((hS k).mpr hk)]
        exact (hA k).resolve_left hk
    have hcard : S.card = t + 1 := by
      have h1 : ∑ k, p k = ∑ k ∈ S, 1 / ((t : ℝ) + 1) := by
        rw [Finset.sum_congr rfl (fun k _ => hpS k), Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (S.card : ℝ) = (t : ℝ) + 1 := by
        field_simp at h1
        linarith
      exact_mod_cast h2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k0, hk0⟩ := hne
    refine ⟨S, hcard, hpS, (g : ℝ) * α k0, ?_⟩
    have hcount := thm514iii_count' p α hg hp hsum h
    rw [← hSe] at hcount
    have hw' : (starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k0 * I) = 1 := zunit g (α k0)
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have hu : ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k * I)) ^ (t + 1) = 1 := by
        by_cases hkk : k = k0
        · rw [hkk, hw', one_pow]
        · have hF := fejer_real p α hg hsum h k0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)] at hF
          have hk0term : p k0 * Complex.normSq (∑ q ∈ range (t + 1),
              ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k0 * I)) ^ q) = (t : ℝ) + 1 := by
            simp only [hw', one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            rw [show ((t + 1 : ℕ) : ℂ) = (((t : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
              Complex.normSq_ofReal, hpS k0, if_pos hk0]
            field_simp
          rw [hk0term] at hF
          have hrest : ∑ k ∈ Finset.univ.erase k0, p k * Complex.normSq (∑ q ∈ range (t + 1),
              ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k * I)) ^ q) = 0 := by linarith
          have hz := (Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ => mul_nonneg (hp k) (Complex.normSq_nonneg _))).mp hrest k
            (Finset.mem_erase.mpr ⟨hkk, Finset.mem_univ k⟩)
          have hpk : p k ≠ 0 := (hS k).mp hk
          have hQ : (∑ q ∈ range (t + 1),
              ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k * I)) ^ q) = 0 := by
            rcases mul_eq_zero.mp hz with h1 | h1
            · exact absurd h1 hpk
            · exact Complex.normSq_eq_zero.mp h1
          have hgeo := mul_geom_sum
            ((starRingEnd ℂ) (exp (g * α k0 * I)) * exp (g * α k * I)) (t + 1)
          rw [hQ, mul_zero] at hgeo
          exact sub_eq_zero.mp hgeo.symm
      obtain ⟨j, hj, hj'⟩ := root_of_unity_form (t + 1) (Nat.succ_pos t) _ hu
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
      have hw2 : exp (g * α k0 * I) * (starRingEnd ℂ) (exp (g * α k0 * I)) = 1 := by
        rw [mul_comm]; exact hw'
      have e1 : exp (g * α k * I) =
          exp (g * α k0 * I) * exp (2 * Real.pi * I * (j / ((t + 1 : ℕ) : ℂ))) := by
        rw [← hj', ← mul_assoc, hw2, one_mul]
      change exp ((((g : ℝ) * α k0 + 2 * Real.pi * j / (t + 1) : ℝ) : ℂ) * I) = exp (g * α k * I)
      rw [e1, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · refine le_trans (Finset.card_image_le.trans ?_) hcount
      simp
  · rintro ⟨S, hcard, hpS, _⟩
    unfold entropy
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin M)), -(p k * Real.logb 2 (p k)) =
        if k ∈ S then (1 / ((t : ℝ) + 1)) * Real.logb 2 ((t : ℝ) + 1) else 0 := by
      intro k _
      rw [hpS k]
      split_ifs
      · rw [one_div, Real.logb_inv]; ring
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard,
      nsmul_eq_mul]
    push_cast
    field_simp

end IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem solution {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) :
    entropy p = Real.logb 2 (t + 1) ↔
      ∃ S : Finset (Fin M), S.card = t + 1 ∧
        (∀ k, p k = if k ∈ S then 1 / ((t : ℝ) + 1) else 0) ∧
        ∃ β : ℝ, S.image (fun k => Complex.exp (g * α k * Complex.I)) =
          (Finset.range (t + 1)).image
            (fun j : ℕ => Complex.exp (((β + 2 * Real.pi * j / (t + 1) : ℝ) : ℂ) * Complex.I)) :=
  Dev.thm514iii_equality' p α hg hp hsum h
