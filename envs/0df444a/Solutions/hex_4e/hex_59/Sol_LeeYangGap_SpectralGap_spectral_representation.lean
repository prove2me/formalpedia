-- Prove2me | solution 1 for LeeYangGap.SpectralGap.spectral_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:24:40.890545+00:00
-- url     : https://prove2.me/submissions/f050d201-3a86-4dde-8309-1746aa7afaac

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
import Theorems.hex_58.hex_b7.Thm_LeeYangGap_SpectralGap_mexp_smul_hermitian
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

lemma SPEC_tr3 {ι : Type*} [Fintype ι] [DecidableEq ι] (U X Y : Operator ι)
    (hsU : star U * U = 1) (d1 d2 d3 : ι → ℂ) :
    Matrix.trace ((U * Matrix.diagonal d1 * star U) * X * (U * Matrix.diagonal d2 * star U) * Y *
      (U * Matrix.diagonal d3 * star U)) =
      ∑ l, ∑ l', d1 l * (star U * X * U) l l' * d2 l' * (star U * Y * U) l' l * d3 l := by
  have hm : (U * Matrix.diagonal d1 * star U) * X * (U * Matrix.diagonal d2 * star U) * Y *
      (U * Matrix.diagonal d3 * star U) =
      U * (Matrix.diagonal d1 * (star U * X * U) * Matrix.diagonal d2 * (star U * Y * U) *
        Matrix.diagonal d3) * star U := by
    simp only [Matrix.mul_assoc]
  rw [hm, Matrix.trace_mul_cycle, hsU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag]
  congr 1; ext l
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  congr 1; ext l'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma SPEC_tr1 {ι : Type*} [Fintype ι] [DecidableEq ι] (U X : Operator ι)
    (hsU : star U * U = 1) (hUs : U * star U = 1) (d1 : ι → ℂ) :
    Matrix.trace ((U * Matrix.diagonal d1 * star U) * X) = ∑ l, d1 l * (star U * X * U) l l := by
  have hm : (U * Matrix.diagonal d1 * star U) * X = U * (Matrix.diagonal d1 * (star U * X * U)) * star U := by
    simp only [Matrix.mul_assoc]
    rw [hUs, Matrix.mul_one]
  rw [hm, Matrix.trace_mul_cycle, hsU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]

lemma SPEC_alg {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (a : ι → ι → ℂ) (Z : ℝ)
    (hZ : Z = ∑ l, w l ^ 2) (hZp : Z ≠ 0) (m : ℂ)
    (hm : m = (Z : ℂ)⁻¹ * ∑ l, ((w l ^ 2 : ℝ) : ℂ) * a l l) :
    (Z : ℂ)⁻¹ * ∑ l, ∑ l', ((w l * w l' : ℝ) : ℂ) * (a l l' * a l' l) - m ^ 2 =
      (Z : ℂ)⁻¹ * ∑ l, ∑ l', ((w l * w l' : ℝ) : ℂ) *
        ((a l l' - if l = l' then m else 0) * (a l' l - if l = l' then m else 0)) := by
  have hrow : ∀ l, ∑ l', ((w l * w l' : ℝ) : ℂ) *
        ((a l l' - if l = l' then m else 0) * (a l' l - if l = l' then m else 0)) =
      ∑ l', ((w l * w l' : ℝ) : ℂ) * (a l l' * a l' l) +
        ((w l ^ 2 : ℝ) : ℂ) * (m ^ 2 - 2 * m * a l l) := by
    intro l
    have : ∀ l', ((w l * w l' : ℝ) : ℂ) *
        ((a l l' - if l = l' then m else 0) * (a l' l - if l = l' then m else 0)) =
        ((w l * w l' : ℝ) : ℂ) * (a l l' * a l' l) +
          (if l = l' then ((w l ^ 2 : ℝ) : ℂ) * (m ^ 2 - 2 * m * a l l) else 0) := by
      intro l'
      by_cases hll : l = l'
      · subst hll; simp only [if_true]; push_cast; ring
      · simp [hll]
    rw [Finset.sum_congr rfl (fun l' _ => this l'), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp_rw [hrow, Finset.sum_add_distrib]
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZp
  have hT : ∑ l, ((w l ^ 2 : ℝ) : ℂ) * (m ^ 2 - 2 * m * a l l) =
      (Z : ℂ) * m ^ 2 - 2 * m * ((Z : ℂ) * m) := by
    have hZm : (Z : ℂ) * m = ∑ l, ((w l ^ 2 : ℝ) : ℂ) * a l l := by
      rw [hm, mul_inv_cancel_left₀ hZc]
    have hZs : (Z : ℂ) = ∑ l, ((w l ^ 2 : ℝ) : ℂ) := by rw [hZ, Complex.ofReal_sum]
    rw [hZm, hZs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _; ring
  rw [mul_add, hT]
  field_simp
  ring

theorem SPEC_spec_rep {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι)
    (hH : H.IsHermitian) (A : Operator ι) (hA : A.IsHermitian) (β : ℝ) :
    twoPoint H A A β (β/2) - (mean H A β)^2 = (midpointSpectralSum H A β : ℂ) ∧
    0 ≤ midpointSpectralSum H A β := by
  set U : Operator ι := (hH.eigenvectorUnitary : Operator ι) with hUdef
  set E := hH.eigenvalues with hE
  have hsU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hexp : ∀ c : ℂ, mexp (c • H) = U * Matrix.diagonal (fun l => Complex.exp (c * E l)) * star U :=
    fun c => mexp_smul_hermitian H hH c
  have hen : energies H = E := by simp [energies, hH, hE]
  have heb : eigenbasisMatrix H = U := by simp [eigenbasisMatrix, hH, hUdef]
  set At := star U * A * U with hAt
  have hAtH : At.IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul U hA
    rwa [← Matrix.star_eq_conjTranspose] at this
  have hconj : ∀ l l', star (At l l') = At l' l := fun l l' => hAtH.apply l' l
  have hdiag : ∀ l, At l l = ((At l l).re : ℂ) := by
    intro l
    have h1 := hconj l l
    apply Complex.ext
    · simp
    · have : (At l l).im = -(At l l).im := by
        have := congrArg Complex.im h1
        simpa using this.symm
      simp; linarith
  set w : ι → ℝ := fun l => Real.exp (-(β / 2) * E l) with hw
  have hwpos : ∀ l, 0 < w l := fun l => Real.exp_pos _
  set Zr : ℝ := ∑ l, w l ^ 2 with hZr
  have hUs : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hw2 : ∀ l, Complex.exp (-(β:ℂ) * E l) = ((w l ^ 2 : ℝ) : ℂ) := by
    intro l
    rw [hw]; simp only
    rw [← Real.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hpart : partition H β = (Zr : ℂ) := by
    unfold partition
    rw [hexp, Matrix.trace_mul_cycle, hsU, Matrix.one_mul, Matrix.trace_diagonal]
    simp only [hw2]
    rw [hZr, Complex.ofReal_sum]
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨?_, ?_⟩ <;> simp [twoPoint, mean, midpointSpectralSum, Matrix.trace]
  obtain ⟨l0⟩ := hι
  have hZpos : 0 < Zr :=
    lt_of_lt_of_le (pow_pos (hwpos l0) 2)
      (Finset.single_le_sum (f := fun l => w l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l0))
  have hgibbs : gibbs H β =
      (Zr:ℂ)⁻¹ • (U * Matrix.diagonal (fun l => Complex.exp (-(β:ℂ) * E l)) * star U) := by
    unfold gibbs; rw [hpart, hexp]
  set m := mean H A β with hmdef
  have hm : m = (Zr:ℂ)⁻¹ * ∑ l, ((w l ^ 2 : ℝ) : ℂ) * At l l := by
    rw [hmdef]; unfold mean
    rw [hgibbs, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, SPEC_tr1 U A hsU hUs]
    simp only [hw2]
    rfl
  have htp : twoPoint H A A β (β/2) =
      (Zr:ℂ)⁻¹ * ∑ l, ∑ l', ((w l * w l' : ℝ) : ℂ) * (At l l' * At l' l) := by
    unfold twoPoint
    rw [hgibbs, hexp, hexp]
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [SPEC_tr3 U A A hsU]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun l' _ => ?_))
    have e1 : Complex.exp (-(β:ℂ) * E l) * Complex.exp (((β/2 : ℝ) : ℂ) * E l) = (w l : ℂ) := by
      rw [← Complex.exp_add, hw]; simp only; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have e2 : Complex.exp (-((β/2 : ℝ) : ℂ) * E l') = (w l' : ℂ) := by
      rw [hw]; simp only; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [show ∀ a X b Y c : ℂ, a * X * b * Y * c = (a * c) * b * (X * Y) from
      fun a X b Y c => by ring, e1, e2]
    push_cast; ring
  have hcen : (eigenbasisMatrix H)ᴴ * centered H A β * eigenbasisMatrix H = At - m • (1 : Operator ι) := by
    rw [heb, ← Matrix.star_eq_conjTranspose]
    show star U * (A - m • 1) * U = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hsU]
  have hmreal : (starRingEnd ℂ) m = m := by
    rw [hm, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    congr 1; refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, Complex.conj_ofReal]; congr 1; exact hconj l l
  have hmid : (midpointSpectralSum H A β : ℂ) = (Zr:ℂ)⁻¹ * ∑ l, ∑ l', ((w l * w l' : ℝ) : ℂ) *
        ((At l l' - if l = l' then m else 0) * (At l' l - if l = l' then m else 0)) := by
    unfold midpointSpectralSum
    rw [hcen, hpart, hen, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
    congr 1
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    have hexpw : Real.exp (-β * (E l + E l') / 2) = w l * w l' := by
      rw [hw]; simp only; rw [← Real.exp_add]; congr 1; ring
    have hent : (At - m • (1 : Operator ι)) l l' = At l l' - if l = l' then m else 0 := by
      simp [Matrix.sub_apply, Matrix.one_apply]
    rw [Complex.ofReal_mul, hexpw, ← Complex.mul_conj, hent]
    congr 2
    rw [map_sub, apply_ite (starRingEnd ℂ), hmreal, map_zero]
    rw [show (starRingEnd ℂ) (At l l') = At l' l from hconj l l']
  refine ⟨?_, ?_⟩
  · rw [htp, hmid]; exact SPEC_alg w At Zr hZr hZpos.ne' m hm
  · unfold midpointSpectralSum
    rw [hpart, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hZpos.le) (Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun l' _ => mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (A : QOp n) (hA : A.IsHermitian) :
    twoPoint (fieldHamiltonian B h) A A β (β/2) - (mean (fieldHamiltonian B h) A β)^2 =
      (midpointSpectralSum (fieldHamiltonian B h) A β : ℂ) ∧
    0 ≤ midpointSpectralSum (fieldHamiltonian B h) A β :=
  SPEC_spec_rep _ (field_basic B h).1 A hA β
