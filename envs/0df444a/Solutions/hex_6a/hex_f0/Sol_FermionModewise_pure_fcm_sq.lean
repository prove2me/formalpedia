-- Prove2me | solution 1 for FermionModewise.pure_fcm_sq
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:51.9984+00:00
-- url     : https://prove2.me/submissions/32ca6916-f3e8-441d-b089-8d71e60add78

import Mathlib
import Definitions.hex_cc.hex_1d.Def_FermionModewise_IsPureGaussian
import Definitions.hex_53.hex_ea.Def_FermionModewise_majorana
import Definitions.hex_4c.hex_77.Def_FermionModewise_fcm

open Matrix FermionModewise

section

variable {ι μ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

-- The Clifford relations for quadratures.
private def anti (X Y : Matrix ι ι ℂ) := X * Y + Y * X

omit [Fintype μ] in
private lemma clifford {b : μ → Matrix ι ι ℂ} (hb : IsCAR b)
    (p q : μ × Fin 2) :
    majorana b p * majorana b q + majorana b q * majorana b p =
      if p = q then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
  have al (X Y Z : Matrix ι ι ℂ) : anti (X + Y) Z = anti X Z + anti Y Z := by
    simp only [anti, add_mul, mul_add]; abel
  have ar (X Y Z : Matrix ι ι ℂ) : anti X (Y + Z) = anti X Y + anti X Z := by
    simp only [anti, add_mul, mul_add]; abel
  have sl (X Y Z : Matrix ι ι ℂ) : anti (X - Y) Z = anti X Z - anti Y Z := by
    simp only [anti, sub_mul, mul_sub]; abel
  have sr (X Y Z : Matrix ι ι ℂ) : anti X (Y - Z) = anti X Y - anti X Z := by
    simp only [anti, sub_mul, mul_sub]; abel
  have ml (a : ℂ) (X Y : Matrix ι ι ℂ) : anti (a • X) Y = a • anti X Y := by
    simp only [anti, smul_mul_assoc, mul_smul_comm, smul_add]
  have mr (a : ℂ) (X Y : Matrix ι ι ℂ) : anti X (a • Y) = a • anti X Y := by
    simp only [anti, smul_mul_assoc, mul_smul_comm, smul_add]
  have aa (i j : μ) : anti (b i) (b j) = 0 := hb.1 i j
  have ad (i j : μ) : anti (b i) (b j)ᴴ = if i = j then 1 else 0 := hb.2 i j
  have da (i j : μ) : anti (b i)ᴴ (b j) = if i = j then 1 else 0 := by
    rw [anti, add_comm, hb.2]
    simp only [eq_comm]
  have dd (i j : μ) : anti (b i)ᴴ (b j)ᴴ = 0 := by
    simpa [anti] using congrArg Matrix.conjTranspose (hb.1 j i)
  change anti (majorana b p) (majorana b q) = _
  obtain ⟨i, a⟩ := p
  obtain ⟨j, d⟩ := q
  fin_cases a <;> fin_cases d <;> by_cases h : i = j <;>
    simp [majorana, al, ar, sl, sr, ml, mr, aa, ad, da, dd, h, smul_smul,
      Complex.I_mul_I, two_smul, smul_sub]

-- Express a Hermitian combination in the real quadrature basis.
omit [Fintype ι] [DecidableEq ι] in
private lemma real_pair (z : ℂ) (X : Matrix ι ι ℂ) :
    z • X + star z • Xᴴ =
      (z.re : ℂ) • (X + Xᴴ) + (z.im : ℂ) • (Complex.I • (X - Xᴴ)) := by
  have hz : (z.re : ℂ) - z.im * Complex.I = star z := by
    apply Complex.ext <;> simp
  calc
    _ = ((z.re : ℂ) + z.im * Complex.I) • X +
        ((z.re : ℂ) - z.im * Complex.I) • Xᴴ := by rw [Complex.re_add_im, hz]
    _ = _ := by simp only [add_smul, sub_smul, smul_add, smul_sub, smul_smul]; abel

private lemma real_rotation {b c : μ → Matrix ι ι ℂ} (hc : IsCanonicalFamily b c) :
    ∃ O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ, ∀ p, majorana c p =
      ∑ q, (O p q : ℂ) • majorana b q := by
  obtain ⟨u, v, huv⟩ := hc.2
  let z (p : μ × Fin 2) (j : μ) : ℂ :=
    if p.2 = 0 then u p.1 j + star (v p.1 j)
    else Complex.I * (u p.1 j - star (v p.1 j))
  refine ⟨Matrix.of (fun p q => if q.2 = 0 then (z p q.1).re else (z p q.1).im), ?_⟩
  intro p
  calc
    _ = ∑ j, (z p j • b j + star (z p j) • (b j)ᴴ) := by
      by_cases h : p.2 = 0
      · simp only [majorana, if_pos h, huv, conjTranspose_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [z, if_pos h, conjTranspose_add, conjTranspose_smul,
          conjTranspose_conjTranspose, star_add, star_star, add_smul]
        abel
      · simp only [majorana, if_neg h, huv, conjTranspose_sum, ← Finset.sum_sub_distrib,
          Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [z, if_neg h, conjTranspose_add, conjTranspose_smul,
          conjTranspose_conjTranspose, star_mul, star_sub, star_star,
          show star Complex.I = -Complex.I from Complex.conj_I,
          mul_neg, mul_comm _ Complex.I, neg_smul, mul_smul,
          sub_smul, smul_sub, smul_add]
        abel
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, real_pair, Matrix.of_apply,
        majorana, if_true, one_ne_zero, if_false]

-- Real and imaginary parts of the two-point function transform by congruence.
private noncomputable def corr (γ : ν → Matrix ι ι ℂ) (ψ : ι → ℂ) (z : ℂ) :
    Matrix ν ν ℝ := Matrix.of fun p q => (z * (star ψ ⬝ᵥ ((γ p * γ q) *ᵥ ψ))).re

omit [DecidableEq ι] in
private lemma corr_rotate [Fintype ν] (γ δ : ν → Matrix ι ι ℂ) (ψ : ι → ℂ)
    (O : Matrix ν ν ℝ) (ho : ∀ p, δ p = ∑ q, (O p q : ℂ) • γ q) (z : ℂ) :
    corr δ ψ z = O * corr γ ψ z * Oᵀ := by
  ext p q
  simp only [corr, Matrix.of_apply, ho, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re, Complex.mul_im]
  ring

omit [Fintype μ] in
private lemma corr_symm {b : μ → Matrix ι ι ℂ} (hb : IsCAR b)
    {ψ : ι → ℂ} (hn : star ψ ⬝ᵥ ψ = 1) :
    corr (majorana b) ψ (1/2) + (corr (majorana b) ψ (1/2))ᵀ = 1 := by
  ext p q
  simp only [corr, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
    ← Complex.add_re, ← mul_add, ← dotProduct_add, ← add_mulVec, clifford hb]
  by_cases h : p = q <;> simp [h, smul_mulVec, dotProduct_smul, hn, Matrix.one_apply]

omit [DecidableEq ι] in
private lemma corr_skew (γ : ν → Matrix ι ι ℂ) (ψ : ι → ℂ) :
    fcm γ ψ = corr γ ψ (1 / (2 * Complex.I)) - (corr γ ψ (1 / (2 * Complex.I)))ᵀ := by
  ext p q
  simp [fcm, corr, sub_mulVec, dotProduct_sub, mul_sub]
  ring

private lemma transport {b c : μ → Matrix ι ι ℂ} (hb : IsCAR b) (hc : IsCanonicalFamily b c)
    {ψ : ι → ℂ} (hn : star ψ ⬝ᵥ ψ = 1)
    (hs : fcm (majorana c) ψ * fcm (majorana c) ψ = -1) :
    fcm (majorana b) ψ * fcm (majorana b) ψ = -1 := by
  obtain ⟨O, ho⟩ := real_rotation hc
  have rot := corr_rotate _ _ ψ O ho
  have hOO : O * Oᵀ = 1 := by
    have h := corr_symm hc.1 hn
    rw [rot, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      ← Matrix.add_mul, ← Matrix.mul_add, corr_symm hb hn, Matrix.mul_one] at h
    exact h
  have hOO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hOO
  have hf : fcm (majorana c) ψ = O * fcm (majorana b) ψ * Oᵀ := by
    rw [corr_skew, corr_skew, rot, transpose_mul, transpose_mul, transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc O _ Oᵀ, Matrix.mul_assoc O _ Oᵀ]
  have hback : fcm (majorana b) ψ = Oᵀ * fcm (majorana c) ψ * O := by
    rw [hf, Matrix.mul_assoc _ _ O, Matrix.mul_assoc _ Oᵀ O, hOO', Matrix.mul_one,
      ← Matrix.mul_assoc, hOO', Matrix.one_mul]
  rw [hback, Matrix.mul_assoc, Matrix.mul_assoc Oᵀ _ O, ← Matrix.mul_assoc O Oᵀ, hOO,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Oᵀ _ (fcm (majorana c) ψ), hs, Matrix.mul_neg,
    Matrix.mul_one, Matrix.neg_mul, hOO']

-- In the canonical basis the signed mode commutator has eigenvalue -1.
private noncomputable def parityOp (X : Matrix ι ι ℂ) (l : ℝ) :=
  (l : ℂ) • (Xᴴ * X - X * Xᴴ)

private lemma fixed_mode {ψ : ι → ℂ} {H : Matrix ι ι ℂ}
    (hf : ((1 / 2 : ℂ) • (1 - H)) *ᵥ ψ = ψ) : H *ᵥ ψ = -ψ := by
  have h := congrArg (fun v : ι → ℂ => (2 : ℂ) • v) hf
  rw [smul_mulVec, smul_smul, show (2 : ℂ) * (1/2) = 1 by norm_num, one_smul,
    sub_mulVec, one_mulVec, sub_eq_add_neg, two_smul] at h
  exact neg_eq_iff_eq_neg.mp (add_left_cancel h)

omit [DecidableEq ι] in
private lemma zero_expectation {ψ : ι → ℂ} {H T : Matrix ι ι ℂ}
    (hh : Hᴴ = H) (he : H *ᵥ ψ = -ψ) (ha : H * T = -(T * H)) :
    star ψ ⬝ᵥ (T *ᵥ ψ) = 0 := by
  have hv : star ψ ᵥ* H = -star ψ := by
    simpa only [star_mulVec, hh, star_neg] using congrArg star he
  have h := congrArg (fun S => star ψ ⬝ᵥ (S *ᵥ ψ)) ha
  rw [← mulVec_mulVec, dotProduct_mulVec, hv, neg_dotProduct, neg_mulVec,
    ← mulVec_mulVec, he, mulVec_neg, neg_neg] at h
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h.symm)

omit [Fintype μ] in
private lemma mode_prod {c : μ → Matrix ι ι ℂ} (hc : IsCAR c) (i : μ) :
    majorana c (i, 0) * majorana c (i, 1) =
      Complex.I • ((c i)ᴴ * c i - c i * (c i)ᴴ) := by
  have h : c i * c i = 0 := by
    apply (smul_eq_zero_iff_right (show (2 : ℂ) ≠ 0 by norm_num)).mp
    rw [two_smul]
    exact hc.1 i i
  have hd : (c i)ᴴ * (c i)ᴴ = 0 := by
    simpa using congrArg Matrix.conjTranspose h
  simp [majorana, mul_sub, add_mul, h, hd]

omit [Fintype μ] in
private lemma anticomm {c : μ → Matrix ι ι ℂ} (hc : IsCAR c)
    {p q : μ × Fin 2} (h : p ≠ q) :
    majorana c p * majorana c q = -(majorana c q * majorana c p) := by
  rw [eq_neg_iff_add_eq_zero, clifford hc, if_neg h]

omit [Fintype μ] in
private lemma fcm_ne {c : μ → Matrix ι ι ℂ} (hc : IsCAR c) (ψ : ι → ℂ)
    {p q : μ × Fin 2} (h : p ≠ q) :
    fcm (majorana c) ψ p q =
      ((1 / Complex.I) * (star ψ ⬝ᵥ ((majorana c p * majorana c q) *ᵥ ψ))).re := by
  rw [fcm, Matrix.of_apply, anticomm hc h.symm, sub_neg_eq_add, add_mulVec, dotProduct_add,
    ← two_mul, ← mul_assoc, show 1 / (2 * Complex.I) * 2 = 1 / Complex.I by
      field_simp]

-- A product from one mode anticommutes with either member of the pair,
-- and commutes with any quadrature from a different mode.
omit [DecidableEq ι] in
private lemma flip_prod {A B X Y : Matrix ι ι ℂ} (hba : B * A = -(A * B))
    (hx : X = A ∨ X = B) (hay : A * Y = -(Y * A)) (hby : B * Y = -(Y * B)) :
    (A * B) * (X * Y) = -((X * Y) * (A * B)) := by
  have hX : (A * B) * X = -(X * (A * B)) := by
    rcases hx with h | h
    · rw [h, Matrix.mul_assoc, hba, Matrix.mul_neg]
    · rw [h, ← Matrix.mul_assoc B A B, hba, Matrix.neg_mul, neg_neg]
  have hY : (A * B) * Y = Y * (A * B) := by
    rw [Matrix.mul_assoc, hby, Matrix.mul_neg, ← Matrix.mul_assoc, hay, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc X, hY, Matrix.mul_assoc X Y]

omit [Fintype μ] in
private lemma fcm_other {c : μ → Matrix ι ι ℂ} (hc : IsCAR c) {ψ : ι → ℂ}
    {i j : μ} (hij : i ≠ j) (a d : Fin 2) {l : ℝ}
    (he : parityOp (c i) l *ᵥ ψ = -ψ) :
    fcm (majorana c) ψ (i, a) (j, d) = 0 := by
  have hh : (parityOp (c i) l)ᴴ = parityOp (c i) l := by
    simp [parityOp, conjTranspose_smul]
  have hx : majorana c (i, a) = majorana c (i, 0) ∨
      majorana c (i, a) = majorana c (i, 1) := by
    fin_cases a <;> simp
  have hpar : parityOp (c i) l =
      ((l : ℂ) * -Complex.I) • (majorana c (i, 0) * majorana c (i, 1)) := by
    rw [mode_prod hc, smul_smul, mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
    rfl
  have ha : parityOp (c i) l * (majorana c (i, a) * majorana c (j, d)) =
      -((majorana c (i, a) * majorana c (j, d)) * parityOp (c i) l) := by
    rw [hpar, smul_mul_assoc, mul_smul_comm, ← smul_neg]
    exact congrArg _ (flip_prod (anticomm hc (by simp)) hx
      (anticomm hc (by simp [hij])) (anticomm hc (by simp [hij])))
  rw [fcm_ne hc ψ (by simp [hij]), zero_expectation hh he ha, mul_zero, Complex.zero_re]

omit [Fintype μ] in
private lemma fcm_pair {c : μ → Matrix ι ι ℂ} (hc : IsCAR c) {ψ : ι → ℂ}
    (hn : star ψ ⬝ᵥ ψ = 1) {i : μ} {l : ℝ} (hl : l * l = 1)
    (he : parityOp (c i) l *ᵥ ψ = -ψ) :
    fcm (majorana c) ψ (i, 0) (i, 1) = -l := by
  have hprod : majorana c (i, 0) * majorana c (i, 1) =
      (Complex.I * (l : ℂ)) • parityOp (c i) l := by
    rw [mode_prod hc, parityOp, smul_smul, mul_assoc, ← Complex.ofReal_mul, hl,
      Complex.ofReal_one, mul_one]
  rw [fcm_ne hc ψ (by simp), hprod, smul_mulVec, he, smul_neg, dotProduct_neg,
    dotProduct_smul, hn, smul_eq_mul, mul_one, mul_neg, ← mul_assoc, one_div,
    inv_mul_cancel₀ Complex.I_ne_zero, one_mul, Complex.neg_re, Complex.ofReal_re]

private lemma block_square (M : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (l : μ → ℝ)
    (hl : ∀ i, l i * l i = 1)
    (hsk : ∀ p q, M p q = -M q p)
    (hp : ∀ i, M (i, 0) (i, 1) = -l i)
    (ho : ∀ i j, i ≠ j → ∀ a d, M (i, a) (j, d) = 0) : M * M = -1 := by
  have hd (p) : M p p = 0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (hsk p p))
  have hp' (i) : M (i, 1) (i, 0) = l i := by rw [hsk, hp, neg_neg]
  ext ⟨i, a⟩ ⟨j, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases d <;>
        simp [Fin.sum_univ_two, hd, hp, hp', hl]
    · simp [ho i j hij, hij]
  · intro k _ hki
    simp [ho i k hki.symm]
  · simp

end

theorem solution {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) (hb : IsCAR b) (ψ : ι → ℂ) (hψ : IsPureGaussian b ψ) :
    fcm (majorana b) ψ * fcm (majorana b) ψ = -1 := by
  obtain ⟨hn, c, hc, l, hl, hf⟩ := hψ
  have he (i) : parityOp (c i) (l i) *ᵥ ψ = -ψ := fixed_mode (hf i)
  have hl' (i) : l i * l i = 1 := by rw [← sq, ← sq_abs, hl, one_pow]
  apply transport hb hc hn
  apply block_square _ l hl'
  · intro p q
    rw [corr_skew, Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.transpose_apply, neg_sub]
  · exact fun i => fcm_pair hc.1 hn (hl' i) (he i)
  · exact fun i _ hij a d => fcm_other hc.1 hij a d (he i)
