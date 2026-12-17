-- Prove2me | solution 1 for RealQT.corollary_A_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:27:29.455345+00:00
-- url     : https://prove2.me/submissions/0b82b09e-ddaf-460b-8b1f-0ae07d553fdc

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Theorems.hex_8d.hex_db.Thm_RealQT_proposition_A_2
import Theorems.hex_a9.hex_f7.Thm_RealQT_proposition_A_7
import Theorems.hex_13.hex_b1.Thm_RealQT_corollary_B_6

open scoped Kronecker Matrix ComplexOrder

open RealQT

namespace A12aux

/-! ### Closed form of `Ī⁽ᴺ⁾`, `J̄⁽ᴺ⁾` -/

/-- `ω(s) = i^{|s|}`. -/
noncomputable def om {N : ℕ} (s : Fin N → Fin 2) : ℂ := ∏ k, Complex.I ^ (s k : ℕ)

lemma Ibar_succ_succ (m : ℕ) (x y : Fin (m + 1 + 1) → Fin 2) :
    Ibar (m + 1 + 1) x y = (1 / 2 : ℝ) *
      (Ibar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
        Jbar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl

lemma Jbar_succ_succ (m : ℕ) (x y : Fin (m + 1 + 1) → Fin 2) :
    Jbar (m + 1 + 1) x y = (1 / 2 : ℝ) *
      (Jbar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
        Ibar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl

lemma IJ2 (a b : Fin 2) :
    ((I2 a b : ℝ) : ℂ) + Complex.I * ((J2 a b : ℝ) : ℂ) =
      Complex.I ^ (a : ℕ) * (starRingEnd ℂ) (Complex.I ^ (b : ℕ)) := by
  fin_cases a <;> fin_cases b <;> simp [I2, J2]

lemma om_snoc {m : ℕ} (s : Fin (m + 1) → Fin 2) :
    om s = om (Fin.init s) * Complex.I ^ (s (Fin.last m) : ℕ) := by
  unfold om
  rw [Fin.prod_univ_castSucc]
  rfl

lemma closed (N : ℕ) (hN : 1 ≤ N) : ∀ s t : Fin N → Fin 2,
    ((Ibar N s t : ℝ) : ℂ) + Complex.I * ((Jbar N s t : ℝ) : ℂ) =
      (((1 / 2 : ℝ) ^ (N - 1) : ℝ) : ℂ) * (om s * (starRingEnd ℂ) (om t)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro s t
    have h1 : Ibar 1 s t = I2 (s 0) (t 0) := rfl
    have h2 : Jbar 1 s t = J2 (s 0) (t 0) := rfl
    rw [h1, h2, IJ2]
    simp [om]
  | succ m hm ih =>
    intro s t
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Ibar_succ_succ, Jbar_succ_succ]
    have key := ih (Fin.init s) (Fin.init t)
    have key2 := IJ2 (s (Fin.last _)) (t (Fin.last _))
    set Ip := Ibar (m' + 1) (Fin.init s) (Fin.init t)
    set Jp := Jbar (m' + 1) (Fin.init s) (Fin.init t)
    set a2 := I2 (s (Fin.last _)) (t (Fin.last _))
    set b2 := J2 (s (Fin.last _)) (t (Fin.last _))
    have e1 : (((1 / 2 : ℝ) * (Ip * a2 - Jp * b2) : ℝ) : ℂ) +
        Complex.I * (((1 / 2 : ℝ) * (Jp * a2 + Ip * b2) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (((Ip : ℂ) + Complex.I * (Jp : ℂ)) * ((a2 : ℂ) + Complex.I * (b2 : ℂ))) := by
      push_cast
      linear_combination (-(1 / 2 : ℂ) * (Jp : ℂ) * (b2 : ℂ)) * Complex.I_sq
    rw [e1, key, key2, om_snoc s, om_snoc t, map_mul]
    have e2 : m' + 1 + 1 - 1 = (m' + 1 - 1) + 1 := by omega
    rw [e2, pow_succ]
    push_cast
    ring

lemma Ibar_re (N : ℕ) (hN : 1 ≤ N) (s t : Fin N → Fin 2) :
    Ibar N s t = (1 / 2 : ℝ) ^ (N - 1) * (om s * (starRingEnd ℂ) (om t)).re := by
  have h := congrArg Complex.re (closed N hN s t)
  rw [Complex.re_ofReal_mul] at h
  simpa using h

lemma Jbar_im (N : ℕ) (hN : 1 ≤ N) (s t : Fin N → Fin 2) :
    Jbar N s t = (1 / 2 : ℝ) ^ (N - 1) * (om s * (starRingEnd ℂ) (om t)).im := by
  have h := congrArg Complex.im (closed N hN s t)
  rw [Complex.im_ofReal_mul] at h
  simpa using h

lemma Ibar_cplx (N : ℕ) (hN : 1 ≤ N) (s t : Fin N → Fin 2) :
    ((Ibar N s t : ℝ) : ℂ) = ((((1 / 2 : ℝ) ^ (N - 1)) / 2 : ℝ) : ℂ) *
      (om s * (starRingEnd ℂ) (om t) + (starRingEnd ℂ) (om s) * om t) := by
  rw [Ibar_re N hN]
  have h := Complex.re_eq_add_conj (om s * (starRingEnd ℂ) (om t))
  push_cast
  rw [h, map_mul, Complex.conj_conj]
  ring

/-! ### Factorization of sums of products over the folds -/

lemma factor {N : ℕ} (f g : Fin N → Fin 2 → ℂ) (R : Fin N → Fin 2 → Fin 2 → ℂ) :
    ∑ t : Fin N → Fin 2, ∑ t' : Fin N → Fin 2,
        (∏ k, f k (t k)) * (∏ k, R k (t k) (t' k)) * (∏ k, g k (t' k)) =
      ∏ k, ∑ a, ∑ b, f k a * R k a b * g k b := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t' _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- The real `2 × 2` representation of `z`, as complex entries. -/
noncomputable def Rc (z : ℂ) (a b : Fin 2) : ℂ :=
  ((I2 a b : ℝ) : ℂ) * (z.re : ℂ) + ((J2 a b : ℝ) : ℂ) * (z.im : ℂ)

lemma S1 (z : ℂ) : ∑ a : Fin 2, ∑ b : Fin 2,
    (starRingEnd ℂ) (Complex.I ^ (a : ℕ)) * Rc z a b * Complex.I ^ (b : ℕ) = 2 * (starRingEnd ℂ) z := by
  simp only [Fin.sum_univ_two, Rc, I2, J2]
  apply Complex.ext <;> simp <;> ring

lemma S2 (z : ℂ) : ∑ a : Fin 2, ∑ b : Fin 2,
    (starRingEnd ℂ) (Complex.I ^ (a : ℕ)) * Rc z a b * (starRingEnd ℂ) (Complex.I ^ (b : ℕ)) = 0 := by
  simp only [Fin.sum_univ_two, Rc, I2, J2]
  apply Complex.ext <;> simp <;> ring

lemma S3 (z : ℂ) : ∑ a : Fin 2, ∑ b : Fin 2,
    Complex.I ^ (a : ℕ) * Rc z a b * Complex.I ^ (b : ℕ) = 0 := by
  simp only [Fin.sum_univ_two, Rc, I2, J2]
  apply Complex.ext <;> simp <;> ring

lemma S4 (z : ℂ) : ∑ a : Fin 2, ∑ b : Fin 2,
    Complex.I ^ (a : ℕ) * Rc z a b * (starRingEnd ℂ) (Complex.I ^ (b : ℕ)) = 2 * z := by
  simp only [Fin.sum_univ_two, Rc, I2, J2]
  apply Complex.ext <;> simp <;> ring

lemma conj_om {N : ℕ} (t : Fin N → Fin 2) :
    (starRingEnd ℂ) (om t) = ∏ k, (starRingEnd ℂ) (Complex.I ^ (t k : ℕ)) := by
  unfold om
  rw [map_prod]

lemma split4 {α β : Type*} [Fintype α] [Fintype β] (k a1 a2 a3 a4 : ℂ)
    (f1 f2 f3 f4 : α → β → ℂ) :
    ∑ t, ∑ t', k * (a1 * f1 t t' + a2 * f2 t t' + a3 * f3 t t' + a4 * f4 t t') =
      k * (a1 * ∑ t, ∑ t', f1 t t' + a2 * ∑ t, ∑ t', f2 t t' + a3 * ∑ t, ∑ t', f3 t t' +
        a4 * ∑ t, ∑ t', f4 t t') := by
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]

/-- Complex form of the key identity. -/
lemma keyC (N : ℕ) (hN : 1 ≤ N) (z : Fin N → ℂ) (s u : Fin N → Fin 2) :
    ∑ t' : Fin N → Fin 2, (∑ t : Fin N → Fin 2, ((Ibar N s t : ℝ) : ℂ) *
        ∏ k, Rc (z k) (t k) (t' k)) * ((Ibar N t' u : ℝ) : ℂ) =
      ((((1 / 2 : ℝ) ^ (N - 1)) / 2 : ℝ) : ℂ) *
        (om s * (starRingEnd ℂ) (om u) * (starRingEnd ℂ) (∏ k, z k) +
          (starRingEnd ℂ) (om s) * om u * (∏ k, z k)) := by
  simp only [Ibar_cplx N hN]
  set c2 : ℂ := ((((1 / 2 : ℝ) ^ (N - 1)) / 2 : ℝ) : ℂ) with hc2_def
  have hc2 : c2 ^ 2 * 2 ^ N = c2 := by
    rw [hc2_def]
    obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    have h2 : ((1 / 2 : ℂ)) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((1 / 2 : ℂ) ^ m / 2) * h2
  have hL : ∑ t' : Fin N → Fin 2, (∑ t : Fin N → Fin 2,
        c2 * (om s * (starRingEnd ℂ) (om t) + (starRingEnd ℂ) (om s) * om t) *
          ∏ k, Rc (z k) (t k) (t' k)) *
        (c2 * (om t' * (starRingEnd ℂ) (om u) + (starRingEnd ℂ) (om t') * om u)) =
      ∑ t : Fin N → Fin 2, ∑ t' : Fin N → Fin 2, c2 ^ 2 *
        (om s * (starRingEnd ℂ) (om u) *
            ((starRingEnd ℂ) (om t) * (∏ k, Rc (z k) (t k) (t' k)) * om t') +
          om s * om u *
            ((starRingEnd ℂ) (om t) * (∏ k, Rc (z k) (t k) (t' k)) * (starRingEnd ℂ) (om t')) +
          (starRingEnd ℂ) (om s) * (starRingEnd ℂ) (om u) *
            (om t * (∏ k, Rc (z k) (t k) (t' k)) * om t') +
          (starRingEnd ℂ) (om s) * om u *
            (om t * (∏ k, Rc (z k) (t k) (t' k)) * (starRingEnd ℂ) (om t'))) := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t' _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hL]
  have hS := split4 (c2 ^ 2) (om s * (starRingEnd ℂ) (om u)) (om s * om u)
    ((starRingEnd ℂ) (om s) * (starRingEnd ℂ) (om u)) ((starRingEnd ℂ) (om s) * om u)
    (fun t t' : Fin N → Fin 2 => (starRingEnd ℂ) (om t) * (∏ k, Rc (z k) (t k) (t' k)) * om t')
    (fun t t' : Fin N → Fin 2 =>
      (starRingEnd ℂ) (om t) * (∏ k, Rc (z k) (t k) (t' k)) * (starRingEnd ℂ) (om t'))
    (fun t t' : Fin N → Fin 2 => om t * (∏ k, Rc (z k) (t k) (t' k)) * om t')
    (fun t t' : Fin N → Fin 2 => om t * (∏ k, Rc (z k) (t k) (t' k)) * (starRingEnd ℂ) (om t'))
  beta_reduce at hS
  rw [hS]
  -- evaluate the four factorized sums
  have F1 : ∑ t : Fin N → Fin 2, ∑ t' : Fin N → Fin 2,
      (starRingEnd ℂ) (om t) * (∏ k, Rc (z k) (t k) (t' k)) * om t' =
        2 ^ N * (starRingEnd ℂ) (∏ k, z k) := by
    simp only [om, map_prod]
    rw [factor (fun _ a => (starRingEnd ℂ) (Complex.I ^ (a : ℕ))) (fun _ b => Complex.I ^ (b : ℕ))
      (fun k => Rc (z k))]
    simp only [S1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have F2 : ∑ t : Fin N → Fin 2, ∑ t' : Fin N → Fin 2,
      (starRingEnd ℂ) (om t) * (∏ k, Rc (z k) (t k) (t' k)) * (starRingEnd ℂ) (om t') = 0 := by
    simp only [conj_om]
    rw [factor (fun _ a => (starRingEnd ℂ) (Complex.I ^ (a : ℕ)))
      (fun _ b => (starRingEnd ℂ) (Complex.I ^ (b : ℕ))) (fun k => Rc (z k))]
    simp only [S2]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) rfl
  have F3 : ∑ t : Fin N → Fin 2, ∑ t' : Fin N → Fin 2,
      om t * (∏ k, Rc (z k) (t k) (t' k)) * om t' = 0 := by
    simp only [om]
    rw [factor (fun _ a => Complex.I ^ (a : ℕ)) (fun _ b => Complex.I ^ (b : ℕ)) (fun k => Rc (z k))]
    simp only [S3]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) rfl
  have F4 : ∑ t : Fin N → Fin 2, ∑ t' : Fin N → Fin 2,
      om t * (∏ k, Rc (z k) (t k) (t' k)) * (starRingEnd ℂ) (om t') = 2 ^ N * (∏ k, z k) := by
    simp only [om, map_prod]
    rw [factor (fun _ a => Complex.I ^ (a : ℕ)) (fun _ b => (starRingEnd ℂ) (Complex.I ^ (b : ℕ)))
      (fun k => Rc (z k))]
    simp only [S4]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [F1, F2, F3, F4]
  linear_combination (om s * (starRingEnd ℂ) (om u) * (starRingEnd ℂ) (∏ k, z k) +
    (starRingEnd ℂ) (om s) * om u * (∏ k, z k)) * hc2

/-- **Key identity**: `Ī (⊗ₖ R(zₖ)) Ī = Re(∏ z) Ī + Im(∏ z) J̄`. -/
lemma key (N : ℕ) (hN : 1 ≤ N) (z : Fin N → ℂ) (s u : Fin N → Fin 2) :
    ∑ t' : Fin N → Fin 2, (∑ t : Fin N → Fin 2, Ibar N s t *
        ∏ k, (I2 (t k) (t' k) * (z k).re + J2 (t k) (t' k) * (z k).im)) * Ibar N t' u =
      Ibar N s u * (∏ k, z k).re + Jbar N s u * (∏ k, z k).im := by
  apply Complex.ofReal_injective
  have hP : ∀ t t' : Fin N → Fin 2,
      ((∏ k, (I2 (t k) (t' k) * (z k).re + J2 (t k) (t' k) * (z k).im) : ℝ) : ℂ) =
        ∏ k, Rc (z k) (t k) (t' k) := by
    intro t t'
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro k _
    simp only [Rc, Complex.ofReal_add, Complex.ofReal_mul]
  have hcast : ((∑ t' : Fin N → Fin 2, (∑ t : Fin N → Fin 2, Ibar N s t *
        ∏ k, (I2 (t k) (t' k) * (z k).re + J2 (t k) (t' k) * (z k).im)) * Ibar N t' u : ℝ) : ℂ) =
      ∑ t' : Fin N → Fin 2, (∑ t : Fin N → Fin 2, ((Ibar N s t : ℝ) : ℂ) *
        ∏ k, Rc (z k) (t k) (t' k)) * ((Ibar N t' u : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro t' _
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [Complex.ofReal_mul, hP]
  rw [hcast, keyC N hN z s u, Ibar_re N hN, Jbar_im N hN]
  set α := om s * (starRingEnd ℂ) (om u) with hα
  have hαc : (starRingEnd ℂ) (om s) * om u = (starRingEnd ℂ) α := by
    rw [hα, map_mul, Complex.conj_conj]
  rw [hαc]
  set Z := ∏ k, z k
  set c := (1 / 2 : ℝ) ^ (N - 1)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.ofReal_mul, Complex.ofReal_add]
    ring

/-! ### Traces -/

lemma base_props : (Ibar 1).trace = 2 ∧ (Jbar 1).trace = 0 := by
  have hI : Ibar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => I2 (x 0) (y 0) := rfl
  have hJ : Jbar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => J2 (x 0) (y 0) := rfl
  have J2_diag : ∀ b : Fin 2, J2 b b = 0 := by intro b; fin_cases b <;> simp [J2]
  refine ⟨?_, ?_⟩
  · simp only [hI, Matrix.trace, Matrix.diag, Matrix.of_apply, I2, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  · simp only [hJ, Matrix.trace, Matrix.diag, Matrix.of_apply, J2_diag, Finset.sum_const_zero]

lemma trace_reindex_self {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma ibar_traces (n : ℕ) (hn : 1 ≤ n) : (Ibar n).trace = 2 ∧ (Jbar n).trace = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact base_props
  | succ n hn ih =>
    obtain ⟨hItr, hJtr⟩ := ih
    obtain ⟨hItr1, hJtr1⟩ := base_props
    obtain ⟨hI, hJ⟩ := corollary_B_6 n 1 hn le_rfl
    refine ⟨?_, ?_⟩
    · rw [hI, trace_reindex_self, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_kronecker,
        Matrix.trace_kronecker, hItr, hJtr, hItr1, hJtr1, smul_eq_mul]
      norm_num
    · rw [hJ, trace_reindex_self, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
        Matrix.trace_kronecker, hItr, hJtr, hItr1, hJtr1, smul_eq_mul]
      norm_num

lemma trace_nGamma (N : ℕ) (hN : 1 ≤ N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : (nGamma N B).trace = 2 * B.trace.re := by
  obtain ⟨hItr, hJtr⟩ := ibar_traces N hN
  unfold nGamma
  rw [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, hItr, hJtr, zero_mul,
    add_zero]
  congr 1
  simp [Matrix.trace, Complex.re_sum]

end A12aux

open A12aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] :
    (∀ ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ, IsDensity ρ → IsDensity ((1 / 2 : ℝ) • nGammaPW ρ)) ∧
    (∀ i (α : Type) [Fintype α] (F : α → Matrix (κ i) (κ i) ℂ),
      IsPOVM F → IsPOVM (fun a => stdMap (F a))) ∧
    (∀ A : ∀ i, Matrix (κ i) (κ i) ℂ, rprodPi (fun i => stdMap (A i)) = nGammaPW (piKron A)) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (A : ∀ i, Matrix (κ i) (κ i) ℂ),
      IsDensity ρ → (∀ i, (A i).IsHermitian) →
      (ρ * piKron A).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * rprodPi (fun i => stdMap (A i))).trace) := by
  set N := Fintype.card (Fin n) with hNdef
  have hN : 1 ≤ N := by rw [hNdef, Fintype.card_fin]; exact hn
  set e' := pwEquiv (Fin n) κ with he'
  set e := orderEnum (Fin n) with he
  -- part 3 first
  have part3 : ∀ A : ∀ i, Matrix (κ i) (κ i) ℂ,
      rprodPi (fun i => stdMap (A i)) = nGammaPW (piKron A) := by
    intro A
    set P := piKron (fun i => stdMap (A i)) with hPdef
    have hPeq : P = Matrix.reindex e' e' (P.submatrix e' e') := by
      ext x y
      simp [Matrix.reindex_apply]
    unfold rprodPi IbarPW nGammaPW
    rw [← hPdef, hPeq]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    ext ⟨s, a⟩ ⟨u, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.submatrix_apply]
    -- the entries of `P` in the phase-left layout
    have hPe : ∀ t t' : Fin N → Fin 2, P (e' (t, a)) (e' (t', b)) =
        ∏ k, (I2 (t k) (t' k) * (A (e k) (a (e k)) (b (e k))).re +
          J2 (t k) (t' k) * (A (e k) (a (e k)) (b (e k))).im) := by
      intro t t'
      rw [hPdef]
      simp only [piKron, Matrix.of_apply]
      rw [← Equiv.prod_comp e]
      apply Finset.prod_congr rfl
      intro k _
      show stdMap (A (e k)) (t (e.symm (e k)), a (e k)) (t' (e.symm (e k)), b (e k)) = _
      simp [stdMap, Matrix.kroneckerMap_apply]
    simp only [hPe]
    rw [key N hN (fun k => A (e k) (a (e k)) (b (e k))) s u]
    unfold nGamma
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, piKron,
      Matrix.of_apply]
    rw [← Equiv.prod_comp e (fun i => A i (a i) (b i))]
  refine ⟨?_, ?_, part3, ?_⟩
  · intro ρ hρ
    obtain ⟨hpsd, htr⟩ := hρ
    obtain ⟨-, -, -, hGpsd, -, -, -⟩ := proposition_A_7 N hN (ι := ∀ i, κ i)
    refine ⟨?_, ?_⟩
    · unfold nGammaPW
      simp only [Matrix.reindex_apply]
      exact ((hGpsd ρ hpsd).submatrix _).smul (by norm_num)
    · unfold nGammaPW
      rw [Matrix.trace_smul, trace_reindex_self, trace_nGamma N hN, htr]
      simp
  · intro i α _ F hF
    obtain ⟨hFpsd, hFsum⟩ := hF
    obtain ⟨-, -, -, hpsd, hone, -, -⟩ := proposition_A_2 (ι := κ i)
    refine ⟨fun a => hpsd _ (hFpsd a), ?_⟩
    have hlin : ∑ a, stdMap (F a) = stdMap (∑ a, F a) := by
      ext x y
      simp only [stdMap, Matrix.sum_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.map_apply, Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hlin, hFsum, hone]
  · intro ρ A _ _
    rw [part3, Matrix.smul_mul, Matrix.trace_smul]
    unfold nGammaPW
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv]
    obtain ⟨-, hmul, -, -, -, -, -⟩ := proposition_A_7 N hN (ι := ∀ i, κ i)
    rw [← hmul, show ((nGamma N (ρ * piKron A)).submatrix e'.symm e'.symm) =
      Matrix.reindex e' e' (nGamma N (ρ * piKron A)) from rfl, trace_reindex_self,
      trace_nGamma N hN, smul_eq_mul]
    ring
