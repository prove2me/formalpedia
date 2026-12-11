-- Prove2me | solution 1 for IlanSharonWolfson2026.thm511
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:37:38.864299+00:00
-- url     : https://prove2.me/submissions/b8f51318-bf8d-4223-bba2-a664549b3b14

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

theorem thm511i' {K t g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (ht : t < d0 K g) (φ θ : ℝ) :
    sigma K t g φ = sigma K t g θ := by
  unfold sigma
  rw [sigmaKey_eq_iff _ _ hg]
  intro q hq1 hqt
  left
  rw [moment_cyc hK, if_neg]
  intro hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem thm511iii' {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (φ θ : ℝ) :
    (∀ t : ℕ, sigma K t g φ = sigma K t g θ) ↔
      Complex.exp (d0 K g * φ * Complex.I) = Complex.exp (d0 K g * θ * Complex.I) := by
  have hd := d0_pos hK g
  rw [exp_d0, exp_d0]
  constructor
  · intro h
    have h1 := h (d0 K g)
    unfold sigma at h1
    rw [sigmaKey_eq_iff _ _ hg] at h1
    rcases h1 (d0 K g) hd le_rfl with h0 | h0
    · rw [moment_cyc hK, if_pos (dvd_refl _)] at h0
      exact absurd h0 one_ne_zero
    · exact h0
  · intro h t
    unfold sigma
    rw [sigmaKey_eq_iff _ _ hg]
    intro q hq1 hqt
    by_cases hdvd : d0 K g ∣ q
    · right
      obtain ⟨m, rfl⟩ := hdvd
      rw [pow_mul, pow_mul, h]
    · left
      rw [moment_cyc hK, if_neg hdvd]

theorem thm511iii_sep' {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (φ θ : ℝ)
    (hne : Complex.exp (d0 K g * φ * Complex.I) ≠ Complex.exp (d0 K g * θ * Complex.I)) {t : ℕ}
    (ht : d0 K g ≤ t) : sigma K t g φ ≠ sigma K t g θ := by
  have hd := d0_pos hK g
  rw [exp_d0, exp_d0] at hne
  intro h
  unfold sigma at h
  rw [sigmaKey_eq_iff _ _ hg] at h
  rcases h (d0 K g) hd ht with h0 | h0
  · rw [moment_cyc hK, if_pos (dvd_refl _)] at h0
    exact absurd h0 one_ne_zero
  · exact hne h0

end IlanSharonWolfson2026.Dev

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026 Complex Matrix Finset


lemma sum_sq_eigenvalues {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}
    (h : A.IsHermitian) : (A * A).trace = ∑ i, ((h.eigenvalues i : ℝ) : ℂ) ^ 2 := by
  have hs := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU : star (h.eigenvectorUnitary : Matrix X X ℂ) * (h.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  generalize (h.eigenvectorUnitary : Matrix X X ℂ) = U at hs hU
  have hD : diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ h.eigenvalues) *
      diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ h.eigenvalues) =
      diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ) ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  generalize diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ h.eigenvalues) = D at hs hD
  have e1 : A * A = U * (D * D) * star U := by
    calc A * A = (U * D * star U) * (U * D * star U) := by rw [← hs]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  rw [e1, Matrix.trace_mul_cycle, hU, Matrix.one_mul, hD, Matrix.trace_diagonal]

lemma eig_cubic {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (h : A.IsHermitian)
    (κ : ℝ) (h3 : A * A * A = ((κ : ℂ) ^ 2) • A) (i : X) :
    h.eigenvalues i ^ 3 = κ ^ 2 * h.eigenvalues i := by
  have hv := h.mulVec_eigenvectorBasis i
  have hne : ∃ x, (h.eigenvectorBasis i) x ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    have h0 : h.eigenvectorBasis i = 0 := by
      ext x
      simpa using hcon x
    exact (h.eigenvectorBasis.orthonormal.ne_zero i) h0
  obtain ⟨x, hx⟩ := hne
  have e1 : (A * A * A) *ᵥ ⇑(h.eigenvectorBasis i) =
      (h.eigenvalues i) • (h.eigenvalues i) • (h.eigenvalues i) • ⇑(h.eigenvectorBasis i) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hv]
  rw [h3, Matrix.smul_mulVec, hv] at e1
  have e2 := congrFun e1 x
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] at e2
  have e3 : (((h.eigenvalues i ^ 3 : ℝ) : ℂ) - ((κ ^ 2 * h.eigenvalues i : ℝ) : ℂ)) *
      (h.eigenvectorBasis i) x = 0 := by
    push_cast
    linear_combination -e2
  rcases mul_eq_zero.mp e3 with h1 | h1
  · have h2 := sub_eq_zero.mp h1
    exact_mod_cast h2
  · exact absurd h1 hx

lemma traceDist_of_cubic {X : Type*} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ)
    (h : (ρ - σ).IsHermitian) (κ : ℝ) (hκ : 0 ≤ κ)
    (h3 : (ρ - σ) * (ρ - σ) * (ρ - σ) = ((κ : ℂ) ^ 2) • (ρ - σ))
    (htr : ((ρ - σ) * (ρ - σ)).trace = 2 * (κ : ℂ) ^ 2) :
    traceDist ρ σ h = κ := by
  unfold traceDist
  have hc := eig_cubic h κ h3
  rcases hκ.eq_or_lt with h0 | hpos
  · have hz : ∀ i, h.eigenvalues i = 0 := by
      intro i
      have e := hc i
      rw [← h0] at e
      have e' : h.eigenvalues i ^ 3 = 0 := by rw [e]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp e'
    simp [hz, ← h0]
  · have habs : ∀ i, |h.eigenvalues i| = h.eigenvalues i ^ 2 / κ := by
      intro i
      have e := hc i
      rw [eq_div_iff hpos.ne']
      have e' : h.eigenvalues i * (h.eigenvalues i ^ 2 - κ ^ 2) = 0 := by
        linear_combination e
      rcases mul_eq_zero.mp e' with h1 | h1
      · rw [h1]; simp
      · have h2 : h.eigenvalues i ^ 2 = κ ^ 2 := by linarith
        have h4 : |h.eigenvalues i| = κ := by
          have := (sq_eq_sq_iff_abs_eq_abs _ _).mp h2
          rwa [abs_of_pos hpos] at this
        rw [h4, h2]; ring
    have hsq := sum_sq_eigenvalues h
    rw [htr] at hsq
    have hsqR : ∑ i, h.eigenvalues i ^ 2 = 2 * κ ^ 2 := by exact_mod_cast hsq.symm
    rw [Finset.sum_congr rfl (fun i _ => habs i), ← Finset.sum_div, hsqR]
    field_simp

lemma traceDist_two_entry {X : Type*} [Fintype X] [DecidableEq X] (ρ σ : Matrix X X ℂ)
    {x1 x0 : X} (hne : x1 ≠ x0) (c : ℂ)
    (hD : ρ - σ = Matrix.single x1 x0 c + Matrix.single x0 x1 (star c)) :
    ∃ h : (ρ - σ).IsHermitian, traceDist ρ σ h = ‖c‖ := by
  have hne' : x0 ≠ x1 := hne.symm
  have hcc : c * star c = ((‖c‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hcc' : star c * c = ((‖c‖ : ℝ) : ℂ) ^ 2 := by rw [mul_comm, hcc]
  have hH : (ρ - σ).IsHermitian := by
    rw [hD]
    ext a b
    rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply, Matrix.single_apply, Matrix.single_apply, star_add, add_comm]
    congr 1
    · by_cases hab : x0 = b ∧ x1 = a
      · rw [if_pos hab, if_pos ⟨hab.2, hab.1⟩, star_star]
      · rw [if_neg hab, if_neg (fun h => hab ⟨h.2, h.1⟩), star_zero]
    · by_cases hab : x1 = b ∧ x0 = a
      · rw [if_pos hab, if_pos ⟨hab.2, hab.1⟩]
      · rw [if_neg hab, if_neg (fun h => hab ⟨h.2, h.1⟩), star_zero]
  have hsq : (ρ - σ) * (ρ - σ) = Matrix.single x1 x1 (((‖c‖ : ℝ) : ℂ) ^ 2) +
      Matrix.single x0 x0 (((‖c‖ : ℝ) : ℂ) ^ 2) := by
    rw [hD, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.single_mul_single_of_ne (h := hne'), Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := hne), hcc, hcc']
    simp
  refine ⟨hH, traceDist_of_cubic ρ σ hH ‖c‖ (norm_nonneg _) ?_ ?_⟩
  · rw [hsq]
    rw [hD, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := hne),
      Matrix.single_mul_single_of_ne (h := hne'), Matrix.single_mul_single_same,
      smul_add, Matrix.smul_single, Matrix.smul_single]
    simp
  · rw [hsq, Matrix.trace_add, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same]
    ring


def cT (t g : ℕ) : Config t g := fun _ => allT g

def cF (t g : ℕ) : Config t g := fun _ => allF g

lemma cT_valid (t g : ℕ) : Valid (cT t g) := fun _ => Or.inr rfl

lemma cF_valid (t g : ℕ) : Valid (cF t g) := fun _ => Or.inl rfl

lemma num_cT (t g : ℕ) : num (cT t g) = t := by
  unfold num cT
  simp

lemma num_cF (t : ℕ) {g : ℕ} (hg : 1 ≤ g) : num (cF t g) = 0 := by
  unfold num cF
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _
  exact allF_ne_allT hg

lemma eq_cT_of_num {t g : ℕ} {x : Config t g} (h : num x = t) : x = cT t g := by
  unfold num at h
  have h1 : (univ.filter (fun c => x c = allT g)) = univ :=
    Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin])
  funext c
  have : c ∈ univ.filter (fun c => x c = allT g) := by rw [h1]; exact mem_univ c
  exact (Finset.mem_filter.mp this).2

lemma eq_cF_of_num {t g : ℕ} {x : Config t g} (hx : Valid x) (h : num x = 0) : x = cF t g := by
  unfold num at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  funext c
  rcases hx c with h1 | h1
  · exact h1
  · exact absurd h1 (h (mem_univ c))

lemma cT_ne_cF {t g : ℕ} (hg : 1 ≤ g) (ht : 1 ≤ t) : cT t g ≠ cF t g := by
  intro h
  have h1 := congrArg num h
  rw [num_cT, num_cF t hg] at h1
  omega


lemma sigmaKey_diff {M : ℕ} (p α : Fin M → ℝ) {g t₀ : ℕ} (hg : 1 ≤ g) (ht₀ : 1 ≤ t₀)
    (hzero : ∀ q : ℕ, 1 ≤ q → q < t₀ → moment p α g q = 0) (φ θ : ℝ) :
    sigmaKey p α t₀ g φ - sigmaKey p α t₀ g θ =
      Matrix.single (cT t₀ g) (cF t₀ g)
        ((1 / 2 : ℂ) ^ t₀ * (exp (φ * I) ^ t₀ - exp (θ * I) ^ t₀) * moment p α g t₀) +
      Matrix.single (cF t₀ g) (cT t₀ g)
        (star ((1 / 2 : ℂ) ^ t₀ * (exp (φ * I) ^ t₀ - exp (θ * I) ^ t₀) * moment p α g t₀)) := by
  ext x y
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases hxy : Valid x ∧ Valid y
  · obtain ⟨hx, hy⟩ := hxy
    have c1 : (cT t₀ g = x ∧ cF t₀ g = y) ↔ (num x = t₀ ∧ num y = 0) := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2]
        exact ⟨num_cT _ _, num_cF _ hg⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(eq_cT_of_num h1).symm, (eq_cF_of_num hy h2).symm⟩
    have c2 : (cF t₀ g = x ∧ cT t₀ g = y) ↔ (num x = 0 ∧ num y = t₀) := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2]
        exact ⟨num_cF _ hg, num_cT _ _⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(eq_cF_of_num hx h1).symm, (eq_cT_of_num h2).symm⟩
    rw [if_congr c1 rfl rfl, if_congr c2 rfl rfl, sigmaKey_valid p α hg _ hx hy,
      sigmaKey_valid p α hg _ hx hy]
    have ha := num_le x
    have hb := num_le y
    generalize num x = a at ha ⊢
    generalize num y = b at hb ⊢
    by_cases hab : a = b
    · subst hab
      rw [phase_cancel, phase_cancel, if_neg (by omega), if_neg (by omega)]
      ring
    by_cases h1 : a = t₀ ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega), Mm_zero_right]
      simp only [pow_zero, mul_one, add_zero]
      ring
    by_cases h2 : a = 0 ∧ b = t₀
    · obtain ⟨rfl, rfl⟩ := h2
      rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, ← Mm_star, Mm_zero_right]
      simp only [pow_zero, one_mul, zero_add, star_mul', star_sub, star_pow]
      have h12 : star ((1 / 2 : ℂ)) = 1 / 2 := by
        rw [Complex.star_def, map_div₀, map_one]
        congr 1
        exact Complex.conj_ofReal 2
      rw [h12]
      ring
    · rw [if_neg h1, if_neg h2]
      have hM : Mm p α g a b = 0 := by
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · rw [← Mm_star, Mm_of_le p α g h.le, hzero _ (by omega) (by omega), star_zero]
        · rw [Mm_of_le p α g h.le, hzero _ (by omega) (by omega)]
      rw [hM]
      ring
  · rw [sigmaKey_invalid p α φ (not_and_or.mp hxy), sigmaKey_invalid p α θ (not_and_or.mp hxy)]
    have n1 : ¬ (cT t₀ g = x ∧ cF t₀ g = y) := by
      rintro ⟨h1, h2⟩
      exact hxy ⟨h1 ▸ cT_valid _ _, h2 ▸ cF_valid _ _⟩
    have n2 : ¬ (cF t₀ g = x ∧ cT t₀ g = y) := by
      rintro ⟨h1, h2⟩
      exact hxy ⟨h1 ▸ cF_valid _ _, h2 ▸ cT_valid _ _⟩
    rw [if_neg n1, if_neg n2]
    ring

lemma norm_exp_sub (a b : ℝ) :
    ‖exp ((a : ℂ) * I) - exp ((b : ℂ) * I)‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have h1 : exp ((a : ℂ) * I) - exp ((b : ℂ) * I) =
      exp ((b : ℂ) * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  simp

theorem thm514ii' {M : ℕ} (p α : Fin M → ℝ) {g t₀ : ℕ} (hg : 1 ≤ g) (ht₀ : 1 ≤ t₀)
    (hzero : ∀ q : ℕ, 1 ≤ q → q < t₀ → moment p α g q = 0) :
    (∀ t : ℕ, t < t₀ → Hides p α t g) ∧
      ∀ φ θ : ℝ, ∃ h : (sigmaKey p α t₀ g φ - sigmaKey p α t₀ g θ).IsHermitian,
        traceDist _ _ h = 2 / 2 ^ t₀ * ‖moment p α g t₀‖ * |Real.sin (t₀ * (φ - θ) / 2)| := by
  constructor
  · intro t ht
    rw [thm514i' p α hg]
    intro q hq1 hqt
    exact hzero q hq1 (by omega)
  · intro φ θ
    obtain ⟨h, hh⟩ := traceDist_two_entry _ _ (cT_ne_cF hg ht₀) _ (sigmaKey_diff p α hg ht₀ hzero φ θ)
    refine ⟨h, ?_⟩
    rw [hh, norm_mul, norm_mul, norm_pow]
    have e1 : exp ((φ : ℂ) * I) ^ t₀ - exp ((θ : ℂ) * I) ^ t₀ =
        exp ((((t₀ : ℝ) * φ : ℝ) : ℂ) * I) - exp ((((t₀ : ℝ) * θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 2 <;> (push_cast; ring)
    rw [e1, norm_exp_sub]
    have e2 : ((t₀ : ℝ) * φ - (t₀ : ℝ) * θ) / 2 = (t₀ : ℝ) * (φ - θ) / 2 := by ring
    have e3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [norm_div]; simp
    rw [e2, e3]
    have e4 : ((1 : ℝ) / 2) ^ t₀ = 1 / 2 ^ t₀ := by rw [one_div, inv_pow, one_div]
    rw [e4]
    ring

theorem thm511ii' {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (φ θ : ℝ) :
    ∃ h : (sigma K (d0 K g) g φ - sigma K (d0 K g) g θ).IsHermitian,
      traceDist _ _ h = 2 / 2 ^ d0 K g * |Real.sin (d0 K g * (φ - θ) / 2)| := by
  unfold sigma
  have hd := d0_pos hK g
  have hzero : ∀ q : ℕ, 1 ≤ q → q < d0 K g →
      moment (fun _ : Fin K => 1 / (K : ℝ)) (fun a => 2 * Real.pi * a / K) g q = 0 := by
    intro q hq1 hq
    rw [moment_cyc hK, if_neg]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨h, hh⟩ := (thm514ii' (fun _ : Fin K => 1 / (K : ℝ)) (fun a => 2 * Real.pi * a / K)
    hg hd hzero).2 φ θ
  refine ⟨h, ?_⟩
  rw [hh, moment_cyc hK, if_pos (dvd_refl _), norm_one, mul_one]

theorem thm511' {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) :
    (∀ t : ℕ, t < d0 K g → ∀ φ θ : ℝ, sigma K t g φ = sigma K t g θ) ∧
    (∀ φ θ : ℝ, ∃ h : (sigma K (d0 K g) g φ - sigma K (d0 K g) g θ).IsHermitian,
      traceDist _ _ h = 2 / 2 ^ d0 K g * |Real.sin (d0 K g * (φ - θ) / 2)|) ∧
    (∀ φ θ : ℝ, ((∀ t : ℕ, sigma K t g φ = sigma K t g θ) ↔
        Complex.exp (d0 K g * φ * Complex.I) = Complex.exp (d0 K g * θ * Complex.I)) ∧
      (Complex.exp (d0 K g * φ * Complex.I) ≠ Complex.exp (d0 K g * θ * Complex.I) →
        ∀ t : ℕ, d0 K g ≤ t → sigma K t g φ ≠ sigma K t g θ)) :=
  ⟨fun _ ht φ θ => thm511i' hK hg ht φ θ, fun φ θ => thm511ii' hK hg φ θ,
    fun φ θ => ⟨thm511iii' hK hg φ θ, fun hne _ ht => thm511iii_sep' hK hg φ θ hne ht⟩⟩

end IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem solution {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) :
    (∀ t : ℕ, t < d0 K g → ∀ φ θ : ℝ, sigma K t g φ = sigma K t g θ) ∧
    (∀ φ θ : ℝ, ∃ h : (sigma K (d0 K g) g φ - sigma K (d0 K g) g θ).IsHermitian,
      traceDist _ _ h = 2 / 2 ^ d0 K g * |Real.sin (d0 K g * (φ - θ) / 2)|) ∧
    (∀ φ θ : ℝ, ((∀ t : ℕ, sigma K t g φ = sigma K t g θ) ↔
        Complex.exp (d0 K g * φ * Complex.I) = Complex.exp (d0 K g * θ * Complex.I)) ∧
      (Complex.exp (d0 K g * φ * Complex.I) ≠ Complex.exp (d0 K g * θ * Complex.I) →
        ∀ t : ℕ, d0 K g ≤ t → sigma K t g φ ≠ sigma K t g θ)) :=
  Dev.thm511' hK hg
