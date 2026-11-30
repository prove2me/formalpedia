-- Prove2me | solution 1 for LeeYangGap.SpectralGap.field_induced_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:09.480796+00:00
-- url     : https://prove2.me/submissions/14979ae7-6b55-4253-8c6e-a9b82ad734d7

import Mathlib
import Theorems.hex_41.hex_46.Thm_LeeYangGap_SpectralGap_correlation_decay
import Theorems.hex_4e.hex_59.Thm_LeeYangGap_SpectralGap_spectral_representation
import Theorems.hex_58.hex_b7.Thm_LeeYangGap_SpectralGap_mexp_smul_hermitian
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace GapG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma star_U_mul_U (H : Operator ι) (hH : H.IsHermitian) :
    star (hH.eigenvectorUnitary : Operator ι) * (hH.eigenvectorUnitary : Operator ι) = 1 :=
  Unitary.coe_star_mul_self _

lemma U_mul_star_U (H : Operator ι) (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Operator ι) * star (hH.eigenvectorUnitary : Operator ι) = 1 :=
  Unitary.coe_mul_star_self _

lemma diag_conj (H : Operator ι) (hH : H.IsHermitian) :
    star (hH.eigenvectorUnitary : Operator ι) * H * (hH.eigenvectorUnitary : Operator ι) =
      Matrix.diagonal (fun l => (hH.eigenvalues l : ℂ)) := by
  have := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at this
  rw [this]; rfl

lemma partition_eq (H : Operator ι) (hH : H.IsHermitian) (β : ℝ) :
    partition H β = ∑ l, ((Real.exp (-β * hH.eigenvalues l) : ℝ) : ℂ) := by
  unfold partition
  rw [mexp_smul_hermitian H hH, Matrix.trace_mul_comm, ← mul_assoc, star_U_mul_U, one_mul,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  push_cast; ring_nf

lemma partition_re (H : Operator ι) (hH : H.IsHermitian) (β : ℝ) :
    (partition H β).re = ∑ l, Real.exp (-β * hH.eigenvalues l) := by
  rw [partition_eq H hH, Complex.re_sum]; simp only [Complex.ofReal_re]

lemma energies_eq (H : Operator ι) (hH : H.IsHermitian) : energies H = hH.eigenvalues := by
  unfold energies; rw [dif_pos hH]

lemma eigenbasis_eq (H : Operator ι) (hH : H.IsHermitian) :
    eigenbasisMatrix H = (hH.eigenvectorUnitary : Operator ι) := by
  unfold eigenbasisMatrix; rw [dif_pos hH]

lemma centered_entry (H A : Operator ι) (hH : H.IsHermitian) (β : ℝ) (l l' : ι) :
    (star (hH.eigenvectorUnitary : Operator ι) * centered H A β *
        (hH.eigenvectorUnitary : Operator ι)) l l' =
      (star (hH.eigenvectorUnitary : Operator ι) * A * (hH.eigenvectorUnitary : Operator ι)) l l'
        - mean H A β * (1 : Operator ι) l l' := by
  unfold centered
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    star_U_mul_U]
  simp


lemma zProduct_herm {n : ℕ} (S : Finset (Fin n)) : (zProduct S).IsHermitian := by
  unfold zProduct
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  show star _ = _
  funext x
  simp only [Pi.star_apply, star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

theorem entry_bound {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B) (h : ℝ) (hh : 0 < h)
    (S : Finset (Fin n)) (hS : S.Nonempty) (β : ℝ) (hβ : 0 < β)
    (hH : (fieldHamiltonian B h).IsHermitian) (l l' : Config n) :
    Complex.normSq ((star (hH.eigenvectorUnitary : QOp n) *
        centered (fieldHamiltonian B h) (zProduct S) β * (hH.eigenvectorUnitary : QOp n)) l l') *
        Real.exp (-β * (hH.eigenvalues l + hH.eigenvalues l') / 2) ≤
      (∑ a, Real.exp (-β * hH.eigenvalues a)) * (decayK B h β * Real.exp (-(h / 2) * (β / 2))) := by
  obtain ⟨hrep, hpos⟩ := spectral_representation hn B hLY h hh β hβ (zProduct S) (zProduct_herm S)
  have hdec := correlation_decay hn B hLY h hh β hβ S hS (β / 2) (by linarith) (by linarith)
  unfold connected at hdec
  rw [hrep, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hdec
  have hmin : min (β / 2) (β - β / 2) = β / 2 := by
    rw [show β - β / 2 = β / 2 by ring, min_self]
  rw [hmin] at hdec
  set H := fieldHamiltonian B h with hHdef
  set U := (hH.eigenvectorUnitary : QOp n)
  set E := hH.eigenvalues
  have hZ : (partition H β).re = ∑ a, Real.exp (-β * E a) := partition_re H hH β
  have hZpos : 0 < ∑ a, Real.exp (-β * E a) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have hmss : midpointSpectralSum H (zProduct S) β = (∑ a, Real.exp (-β * E a))⁻¹ *
      ∑ a : Config n, ∑ b : Config n, Real.exp (-β * (E a + E b) / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) a b) := by
    unfold midpointSpectralSum
    rw [hZ, energies_eq H hH, eigenbasis_eq H hH]; rfl
  rw [hmss] at hdec
  have hterm : Real.exp (-β * (E l + E l') / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) l l') ≤
      ∑ a : Config n, ∑ b : Config n, Real.exp (-β * (E a + E b) / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) a b) := by
    have h1 := Finset.single_le_sum (f := fun b => Real.exp (-β * (E l + E b) / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) l b))
      (fun b _ => mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)) (Finset.mem_univ l')
    have h2 := Finset.single_le_sum (f := fun a => ∑ b : Config n, Real.exp (-β * (E a + E b) / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) a b))
      (fun a _ => Finset.sum_nonneg (fun b _ =>
        mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))) (Finset.mem_univ l)
    exact h1.trans h2
  rw [mul_comm]
  calc Real.exp (-β * (E l + E l') / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) l l')
      ≤ ∑ a : Config n, ∑ b : Config n, Real.exp (-β * (E a + E b) / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) a b) := hterm
    _ = (∑ a, Real.exp (-β * E a)) * ((∑ a, Real.exp (-β * E a))⁻¹ *
      ∑ a : Config n, ∑ b : Config n, Real.exp (-β * (E a + E b) / 2) *
        Complex.normSq ((star U * centered H (zProduct S) β * U) a b)) := by
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdec hZpos.le


open Filter Topology in
lemma le_zero_of_tendsto (a : ℝ) (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ β > 0, a ≤ g β) : a ≤ 0 :=
  ge_of_tendsto hg ((eventually_gt_atTop 0).mono h)

lemma decayK_le {n : ℕ} (B : System n) (hW : 0 ≤ weight B) (h : ℝ) (hh : 0 < h) (β : ℝ)
    (hβ : 1 ≤ β) :
    decayK B h β ≤ (256 * ((n : ℝ) + 6 * weight B) *
      (2 * (48 * ((gamma B h) ^ 2 + weight B) + gamma B h + h + 1)) / h) * β ^ 2 + 2 := by
  have hΓ : 0 ≤ gamma B h := by unfold gamma; positivity
  set W := weight B
  set Γ := gamma B h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcs : cStar B β ≤ ((n : ℝ) + 6 * W) * β := by
    unfold cStar
    apply max_le <;> nlinarith
  have hcs0 : 0 ≤ cStar B β := le_trans hn0 (le_max_left _ _)
  set X := 48 * (Γ ^ 2 + W) + Γ + h + 1
  have hG : decayG B h β ≤ 2 * X * β := by
    unfold decayG cT
    have h1 : 48 * (β * Γ ^ 2 + W) ≤ X * β := by
      have : 0 ≤ Γ ^ 2 := sq_nonneg _
      nlinarith
    have h2 : Γ ≤ X * β := by nlinarith [sq_nonneg Γ]
    have h3 : h ≤ X * β := by nlinarith [sq_nonneg Γ]
    have h4 : (1 : ℝ) ≤ X * β := by nlinarith [sq_nonneg Γ]
    have : max (max (48 * (β * Γ ^ 2 + W)) Γ) (max h 1) ≤ X * β :=
      max_le (max_le h1 h2) (max_le h3 h4)
    linarith
  have hG0 : 0 ≤ decayG B h β := by
    unfold decayG
    have : (1 : ℝ) ≤ max (max (cT B h β) (gamma B h)) (max h 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  unfold decayK
  have hmul : cStar B β * decayG B h β ≤ (((n : ℝ) + 6 * W) * β) * (2 * X * β) :=
    mul_le_mul hcs hG hG0 (by nlinarith)
  have : 256 * cStar B β * decayG B h β / h ≤
      256 * ((n : ℝ) + 6 * W) * (2 * X) / h * β ^ 2 := by
    rw [div_le_iff₀ hh]
    have e : 256 * ((n : ℝ) + 6 * W) * (2 * X) / h * β ^ 2 * h =
        256 * ((((n : ℝ) + 6 * W) * β) * (2 * X * β)) := by field_simp
    rw [e]; nlinarith
  linarith

open Filter Topology in
lemma tendsto_g {n : ℕ} (B : System n) (hW : 0 ≤ weight B) (h : ℝ) (hh : 0 < h) (K c : ℝ)
    (hK : 0 ≤ K) (hc : 0 < c) :
    Tendsto (fun β => K * decayK B h β * Real.exp (-(c * β))) atTop (𝓝 0) := by
  set P := (256 * ((n : ℝ) + 6 * weight B) *
      (2 * (48 * ((gamma B h) ^ 2 + weight B) + gamma B h + h + 1)) / h)
  have h1 : Tendsto (fun β : ℝ => (c * β) ^ 2 * Real.exp (-(c * β))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun β : ℝ => Real.exp (-(c * β))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h3 : Tendsto (fun β : ℝ => K * P / c ^ 2 * ((c * β) ^ 2 * Real.exp (-(c * β))) +
      2 * K * Real.exp (-(c * β))) atTop (𝓝 0) := by
    have := (h1.const_mul (K * P / c ^ 2)).add (h2.const_mul (2 * K))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
  · refine (eventually_ge_atTop 0).mono (fun β _ => ?_)
    have : 0 ≤ decayK B h β := by
      unfold decayK
      have hcs : 0 ≤ cStar B β := le_trans (Nat.cast_nonneg n) (le_max_left _ _)
      have hG0 : 0 ≤ decayG B h β := by
        unfold decayG
        have : (1 : ℝ) ≤ max (max (cT B h β) (gamma B h)) (max h 1) :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      positivity
    positivity
  · refine (eventually_ge_atTop 1).mono (fun β hβ => ?_)
    have hd := decayK_le B hW h hh β hβ
    have he := (Real.exp_pos (-(c * β))).le
    have : K * decayK B h β * Real.exp (-(c * β)) ≤
        K * (P * β ^ 2 + 2) * Real.exp (-(c * β)) := by
      apply mul_le_mul_of_nonneg_right _ he
      exact mul_le_mul_of_nonneg_left hd hK
    refine this.trans (le_of_eq ?_)
    field_simp

/-- Fourier inversion on `{0,1}^n`. -/
lemma fourier_zero {n : ℕ} (φ : Config n → ℂ)
    (hφ : ∀ S : Finset (Fin n), ∑ x, (∏ i ∈ S, (if x i = 0 then (1 : ℂ) else -1)) * φ x = 0) :
    ∀ x, φ x = 0 := by
  intro x0
  have key : ∀ a b : Fin 2, (if a = 0 then (1 : ℂ) else -1) * (if b = 0 then 1 else -1) + 1 =
      if a = b then 2 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num
  have hsum : ∀ x : Config n, ∑ S : Finset (Fin n),
      ∏ i ∈ S, ((if x0 i = 0 then (1 : ℂ) else -1) * (if x i = 0 then 1 else -1)) =
      if x0 = x then (2 : ℂ) ^ n else 0 := by
    intro x
    have hp := Finset.prod_add (fun i => (if x0 i = 0 then (1 : ℂ) else -1) *
      (if x i = 0 then 1 else -1)) (fun _ => (1 : ℂ)) (Finset.univ : Finset (Fin n))
    simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ] at hp
    rw [← hp]
    simp_rw [key]
    split_ifs with hx
    · subst hx; simp
    · obtain ⟨i, hi⟩ : ∃ i, x0 i ≠ x i := by
        by_contra hc; push Not at hc; exact hx (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have h0 : ∑ S : Finset (Fin n), (∏ i ∈ S, (if x0 i = 0 then (1 : ℂ) else -1)) *
      (∑ x, (∏ i ∈ S, (if x i = 0 then (1 : ℂ) else -1)) * φ x) = 0 := by
    simp [hφ]
  have h1 : ∑ S : Finset (Fin n), (∏ i ∈ S, (if x0 i = 0 then (1 : ℂ) else -1)) *
      (∑ x, (∏ i ∈ S, (if x i = 0 then (1 : ℂ) else -1)) * φ x) =
      ∑ x, φ x * ∑ S : Finset (Fin n),
        ∏ i ∈ S, ((if x0 i = 0 then (1 : ℂ) else -1) * (if x i = 0 then 1 else -1)) := by
    simp_rw [Finset.mul_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun S _ => ?_))
    ring
  rw [h1] at h0
  simp_rw [hsum] at h0
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  exact (mul_eq_zero.mp h0).resolve_right h2

lemma conj_entry {n : ℕ} (U : QOp n) (S : Finset (Fin n)) (a b : Config n) :
    (star U * zProduct S * U) a b =
      ∑ x, (∏ i ∈ S, (if x i = 0 then (1 : ℂ) else -1)) * (star (U x a) * U x b) := by
  unfold zProduct
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  ring

lemma pair_false {n : ℕ} (U : QOp n) (hU : star U * U = 1) (l l' : Config n) (hll : l ≠ l')
    (hoff : ∀ S : Finset (Fin n), S.Nonempty → (star U * zProduct S * U) l l' = 0)
    (hdiag : ∀ S : Finset (Fin n), S.Nonempty →
      (star U * zProduct S * U) l l = (star U * zProduct S * U) l' l') : False := by
  have hz0 : zProduct (∅ : Finset (Fin n)) = 1 := by
    unfold zProduct; simp
  have hoff' : ∀ S : Finset (Fin n), (star U * zProduct S * U) l l' = 0 := by
    intro S
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; rw [hz0, Matrix.mul_one, hU]; simp [hll]
    · exact hoff S h
  have hdiag' : ∀ S : Finset (Fin n),
      (star U * zProduct S * U) l l = (star U * zProduct S * U) l' l' := by
    intro S
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; rw [hz0, Matrix.mul_one, hU]; simp
    · exact hdiag S h
  have hφS : ∀ S : Finset (Fin n), ∑ x, (∏ i ∈ S, (if x i = 0 then (1 : ℂ) else -1)) *
      (star (U x l) * U x l') = 0 := fun S => by rw [← conj_entry]; exact hoff' S
  have hφ := fourier_zero (fun x => star (U x l) * U x l') hφS
  have hψS : ∀ S : Finset (Fin n), ∑ x, (∏ i ∈ S, (if x i = 0 then (1 : ℂ) else -1)) *
      (star (U x l) * U x l - star (U x l') * U x l') = 0 := fun S => by
    have := hdiag' S
    rw [conj_entry, conj_entry] at this
    rw [Finset.sum_congr rfl (fun x _ => mul_sub _ _ _), Finset.sum_sub_distrib, this, sub_self]
  have hψ := fourier_zero (fun x => star (U x l) * U x l - star (U x l') * U x l') hψS
  have hone : ∑ x, star (U x l) * U x l = 1 := by
    have := congrFun (congrFun hU l) l
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
    exact this
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone ▸ one_ne_zero : ∑ x, star (U x l) * U x l ≠ 0)
  have h2 : star (U x l') * U x l' ≠ 0 := by
    have this : star (U x l) * U x l - star (U x l') * U x l' = 0 := hψ x
    rw [sub_eq_zero] at this
    rw [← this]; exact hx
  have hl : star (U x l) ≠ 0 := left_ne_zero_of_mul hx
  have hl' : U x l' ≠ 0 := right_ne_zero_of_mul h2
  exact mul_ne_zero hl hl' (show star (U x l) * U x l' = 0 from hφ x)


lemma decayK_nonneg {n : ℕ} (B : System n) (h : ℝ) (hh : 0 < h) (β : ℝ) : 0 ≤ decayK B h β := by
  unfold decayK
  have hcs : 0 ≤ cStar B β := le_trans (Nat.cast_nonneg n) (le_max_left _ _)
  have hG0 : 0 ≤ decayG B h β := by
    unfold decayG
    have : (1 : ℝ) ≤ max (max (cT B h β) (gamma B h)) (max h 1) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  positivity

theorem entry_small {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B) (h : ℝ) (hh : 0 < h)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hH : (fieldHamiltonian B h).IsHermitian) (δ : ℝ)
    (l0 l l' : Config n) (hmin : ∀ a, hH.eigenvalues l0 ≤ hH.eigenvalues a)
    (hl : hH.eigenvalues l ≤ hH.eigenvalues l0 + δ) (hl' : hH.eigenvalues l' ≤ hH.eigenvalues l0 + δ)
    (β : ℝ) (hβ : 0 < β) :
    Complex.normSq ((star (hH.eigenvectorUnitary : QOp n) *
        centered (fieldHamiltonian B h) (zProduct S) β * (hH.eigenvectorUnitary : QOp n)) l l') ≤
      (Fintype.card (Config n) : ℝ) * decayK B h β * Real.exp (-((h / 4 - δ) * β)) := by
  have eb := entry_bound hn B hLY h hh S hS β hβ hH l l'
  set E := hH.eigenvalues
  set N := Complex.normSq ((star (hH.eigenvectorUnitary : QOp n) *
        centered (fieldHamiltonian B h) (zProduct S) β * (hH.eigenvectorUnitary : QOp n)) l l')
  have hN : 0 ≤ N := Complex.normSq_nonneg _
  have hZ : (∑ a, Real.exp (-β * E a)) ≤ (Fintype.card (Config n) : ℝ) * Real.exp (-β * E l0) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => Real.exp (-β * E a))
      (Real.exp (-β * E l0)) (fun a _ => by
        apply Real.exp_le_exp.mpr
        have := hmin a
        nlinarith)
    simpa [nsmul_eq_mul] using this
  have hKd := decayK_nonneg B h hh β
  set w0 := Real.exp (-β * (E l0 + δ))
  have hw0 : 0 < w0 := Real.exp_pos _
  have hw : w0 ≤ Real.exp (-β * (E l + E l') / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have key : Real.exp (-β * E l0) * Real.exp (-(h / 2) * (β / 2)) =
      Real.exp (-((h / 4 - δ) * β)) * w0 := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h1 : N * w0 ≤ (Fintype.card (Config n) : ℝ) * decayK B h β *
      Real.exp (-((h / 4 - δ) * β)) * w0 := by
    calc N * w0 ≤ N * Real.exp (-β * (E l + E l') / 2) := mul_le_mul_of_nonneg_left hw hN
      _ ≤ (∑ a, Real.exp (-β * E a)) * (decayK B h β * Real.exp (-(h / 2) * (β / 2))) := eb
      _ ≤ ((Fintype.card (Config n) : ℝ) * Real.exp (-β * E l0)) *
          (decayK B h β * Real.exp (-(h / 2) * (β / 2))) :=
          mul_le_mul_of_nonneg_right hZ (mul_nonneg hKd (Real.exp_pos _).le)
      _ = (Fintype.card (Config n) : ℝ) * decayK B h β *
          (Real.exp (-β * E l0) * Real.exp (-(h / 2) * (β / 2))) := by ring
      _ = _ := by rw [key]; ring
  exact le_of_mul_le_mul_right h1 hw0

lemma coords_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι) (hH : H.IsHermitian)
    (φ : ι → ℂ) (F : ℂ) (hφ : H *ᵥ φ = F • φ) (a : ι) :
    (hH.eigenvalues a : ℂ) * (star (hH.eigenvectorUnitary : Operator ι) *ᵥ φ) a =
      F * (star (hH.eigenvectorUnitary : Operator ι) *ᵥ φ) a := by
  have hd : star (hH.eigenvectorUnitary : Operator ι) * H =
      Matrix.diagonal (fun l => (hH.eigenvalues l : ℂ)) * star (hH.eigenvectorUnitary : Operator ι) := by
    rw [← diag_conj H hH, Matrix.mul_assoc (star (hH.eigenvectorUnitary : Operator ι) * H),
      U_mul_star_U, Matrix.mul_one]
  have e1 : star (hH.eigenvectorUnitary : Operator ι) *ᵥ (H *ᵥ φ) =
      Matrix.diagonal (fun l => (hH.eigenvalues l : ℂ)) *ᵥ
        (star (hH.eigenvectorUnitary : Operator ι) *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, hd, ← Matrix.mulVec_mulVec]
  rw [hφ, Matrix.mulVec_smul] at e1
  have := congrFun e1 a
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

lemma recover {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι) (hH : H.IsHermitian)
    (φ : ι → ℂ) :
    φ = (hH.eigenvectorUnitary : Operator ι) *ᵥ (star (hH.eigenvectorUnitary : Operator ι) *ᵥ φ) := by
  rw [Matrix.mulVec_mulVec, U_mul_star_U, Matrix.one_mulVec]

end GapG

open GapG in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) :
    HasGroundGap (fieldHamiltonian B h) (h/4) := by
  have hH := (field_basic B h).1
  have hW := ((field_basic B h).2 hLY).1
  set U := (hH.eigenvectorUnitary : QOp n) with hUdef
  set E := hH.eigenvalues with hEdef
  obtain ⟨l0, -, hl0⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  have hmin : ∀ a, E l0 ≤ E a := fun a => hl0 a (Finset.mem_univ a)
  have gap : ∀ l, l ≠ l0 → E l0 + h / 4 ≤ E l := by
    intro l hl
    by_contra hlt
    push Not at hlt
    set δ := E l - E l0 with hδ
    have hc : 0 < h / 4 - δ := by linarith
    have hE0 : E l0 ≤ E l0 + δ := by linarith [hmin l]
    have hEl : E l ≤ E l0 + δ := by linarith
    have hg := tendsto_g B hW h hh (Fintype.card (Config n)) (h / 4 - δ) (Nat.cast_nonneg _) hc
    apply pair_false U (star_U_mul_U _ hH) l0 l (Ne.symm hl)
    · intro S hS
      have hle : Complex.normSq ((star U * zProduct S * U) l0 l) ≤ 0 := by
        apply le_zero_of_tendsto _ _ hg
        intro β hβ
        have := entry_small hn B hLY h hh S hS hH δ l0 l0 l hmin hE0 hEl β hβ
        rw [centered_entry _ _ hH, Matrix.one_apply_ne (Ne.symm hl), mul_zero, sub_zero] at this
        exact this
      exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
    · intro S hS
      have hg4 : Filter.Tendsto (fun β => 4 * ((Fintype.card (Config n) : ℝ) * decayK B h β *
          Real.exp (-((h / 4 - δ) * β)))) Filter.atTop (nhds 0) := by
        simpa using hg.const_mul 4
      have hle : ‖(star U * zProduct S * U) l0 l0 - (star U * zProduct S * U) l l‖ ^ 2 ≤ 0 := by
        apply le_zero_of_tendsto _ _ hg4
        intro β hβ
        have ha := entry_small hn B hLY h hh S hS hH δ l0 l0 l0 hmin hE0 hE0 β hβ
        have hb := entry_small hn B hLY h hh S hS hH δ l0 l l hmin hEl hEl β hβ
        rw [centered_entry _ _ hH, Matrix.one_apply_eq, mul_one, Complex.normSq_eq_norm_sq] at ha hb
        set m := mean (fieldHamiltonian B h) (zProduct S) β
        have htri : ‖(star U * zProduct S * U) l0 l0 - (star U * zProduct S * U) l l‖ ≤
            ‖(star U * zProduct S * U) l0 l0 - m‖ + ‖(star U * zProduct S * U) l l - m‖ := by
          have := norm_sub_le ((star U * zProduct S * U) l0 l0 - m) ((star U * zProduct S * U) l l - m)
          rwa [sub_sub_sub_cancel_right] at this
        change ‖(star U * zProduct S * U) l0 l0 - m‖ ^ 2 ≤ _ at ha
        change ‖(star U * zProduct S * U) l l - m‖ ^ 2 ≤ _ at hb
        set X := ‖(star U * zProduct S * U) l0 l0 - m‖
        set Y := ‖(star U * zProduct S * U) l l - m‖
        set Zd := ‖(star U * zProduct S * U) l0 l0 - (star U * zProduct S * U) l l‖
        set g := (Fintype.card (Config n) : ℝ) * decayK B h β * Real.exp (-((h / 4 - δ) * β))
        have h0 : 0 ≤ Zd := norm_nonneg _
        have hX : 0 ≤ X := norm_nonneg _
        have hY : 0 ≤ Y := norm_nonneg _
        have hsq : Zd ^ 2 ≤ (X + Y) ^ 2 := pow_le_pow_left₀ h0 htri 2
        nlinarith [sq_nonneg (X - Y)]
      have : ‖(star U * zProduct S * U) l0 l0 - (star U * zProduct S * U) l l‖ = 0 := by
        nlinarith [norm_nonneg ((star U * zProduct S * U) l0 l0 - (star U * zProduct S * U) l l)]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hcz : ∀ (φ : Config n → ℂ) (F : ℝ), fieldHamiltonian B h *ᵥ φ = (F : ℂ) • φ →
      ∀ a, (star U *ᵥ φ) a ≠ 0 → E a = F := by
    intro φ F hφ a ha
    have := coords_eig _ hH φ F hφ a
    exact_mod_cast mul_right_cancel₀ ha this
  refine ⟨E l0, hH.eigenvectorBasis l0, hH.eigenvectorBasis.orthonormal.1 l0, ?_, ?_, ?_⟩
  · rw [hH.mulVec_eigenvectorBasis l0]
    ext i
    simp [Pi.smul_apply, hEdef]
  · intro φ hφ
    refine ⟨(star U *ᵥ φ) l0, ?_⟩
    have hzero : ∀ a, a ≠ l0 → (star U *ᵥ φ) a = 0 := by
      intro a ha
      by_contra hne
      have := hcz φ (E l0) hφ a hne
      have := gap a ha
      linarith
    conv_lhs => rw [recover _ hH φ]
    funext x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l0 (fun b _ hb => by rw [hzero b hb, mul_zero])
      (fun h => absurd (Finset.mem_univ l0) h)]
    simp only [Pi.smul_apply, smul_eq_mul, hUdef, Matrix.IsHermitian.eigenvectorUnitary_apply]
    ring
  · intro F φ hφ0 hφ
    have : ∃ a, (star U *ᵥ φ) a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hφ0
      rw [recover _ hH φ]
      have : star U *ᵥ φ = 0 := funext hcon
      rw [this, Matrix.mulVec_zero]
    obtain ⟨a, ha⟩ := this
    have hEa := hcz φ F hφ a ha
    subst hEa
    refine ⟨hmin a, ?_⟩
    by_cases hal : a = l0
    · left; rw [hal]
    · right; exact gap a hal
