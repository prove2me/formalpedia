-- Prove2me | solution 1 for QNonlinSingle.lemma_S15
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:21:02.580363+00:00
-- url     : https://prove2.me/submissions/30ba02e9-d592-4561-b6c8-6ae409404f83

import Mathlib
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open Matrix QNonlinSingle
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MomentEst
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B O ρ : Matrix ι ι ℂ}

lemma positive_pair (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hn : 0 ≤ B := nonneg_iff_posSemidef.mpr hb
  have hs := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have h := (ha.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rw [hs.eq, trace_mul_cycle, CFC.sqrt_mul_sqrt_self B hn, trace_mul_comm] at h
  exact h

lemma pos_norm {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hz
  have h : (z.re : ℂ) = z := Complex.ext rfl hi
  exact (congrArg norm h.symm).trans (Complex.norm_of_nonneg hr)

lemma bound_pair (ha : A.PosSemidef) (hb : B.PosSemidef) (h1 : B ≤ 1) :
    ‖(A * B).trace‖ ≤ A.trace.re := by
  have h := (Complex.nonneg_iff.mp (positive_pair ha (Matrix.le_iff.mp h1))).1
  rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at h
  rw [pos_norm (positive_pair ha hb)]
  exact sub_nonneg.mp h

omit [DecidableEq ι] in
lemma square (ho : O.IsHermitian) : (O * O).PosSemidef := by
  simpa only [ho.eq] using posSemidef_conjTranspose_mul_self O

lemma density_le (h : IsDensity ρ) : ρ ≤ 1 := by
  have hh := h.1.isHermitian
  have hsum := hh.trace_eq_sum_eigenvalues.symm.trans h.2
  have hdiag : (1 - diagonal (RCLike.ofReal ∘ hh.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    rw [← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    rw [← hsum]
    apply Finset.single_le_sum (f := fun i => (↑(hh.eigenvalues i) : ℂ)) _ (Finset.mem_univ i)
    intro j _
    exact Complex.nonneg_iff.mpr ⟨h.1.eigenvalues_nonneg j, rfl⟩
  have hc := hdiag.mul_mul_conjTranspose_same (hh.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [mul_sub, mul_one, sub_mul, ← star_eq_conjTranspose, hh.eigenvectorUnitary.property.2,
      ← Unitary.conjStarAlgAut_apply (S := ℂ), ← hh.spectral_theorem] at hc
  exact Matrix.le_iff.mpr hc

end MomentEst

namespace MomentEst
variable {d : ℕ} {ρ O : Matrix (Fin d) (Fin d) ℂ} {lam mu : ℝ} {ψ : Fin d → ℂ}

lemma principal (h : IsGappedState ρ lam ψ mu) (h1 : mu ≤ 1) : mu ≤ lam := by
  obtain ⟨hd, hu, hv, hg⟩ := h
  by_contra! hlt
  have trivial_orth (x : Fin d → ℂ) (hx : star ψ ⬝ᵥ x = 0) : x = 0 := by
    by_contra hx0
    have hn := (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx0)).1
    have ha := (Complex.nonneg_iff.mp (hd.1.dotProduct_mulVec_nonneg x)).1
    exact (not_lt.mpr (ha.trans (hg x hx))) (mul_neg_of_neg_of_pos (by linarith) hn)
  have allv (x : Fin d → ℂ) : x = (star ψ ⬝ᵥ x) • ψ := by
    apply sub_eq_zero.mp
    apply trivial_orth
    rw [dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  have he : ρ = (lam : ℂ) • vecMulVec ψ (star ψ) := by
    apply Matrix.mulVec_injective
    funext x
    rw [smul_mulVec, vecMulVec_mulVec]
    calc
      ρ *ᵥ x = ρ *ᵥ ((star ψ ⬝ᵥ x) • ψ) := congrArg (ρ *ᵥ ·) (allv x)
      _ = _ := by
        rw [mulVec_smul, hv, smul_comm]
        simp
  have ht := hd.2
  rw [he, trace_smul, trace_vecMulVec, dotProduct_comm, hu, smul_eq_mul, mul_one] at ht
  have : lam = 1 := by exact_mod_cast ht
  linarith

lemma principal_power (h : IsGappedState ρ lam ψ mu) (t : ℕ) :
    ρ ^ t *ᵥ ψ = (lam : ℂ) ^ t • ψ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h.2.2.1, smul_smul, pow_succ]

lemma moment_lb (h : IsGappedState ρ lam ψ mu) (h0 : 0 < mu) (h1 : mu ≤ 1) (t : ℕ) :
    mu ^ t ≤ moment ρ t := by
  have hr : IsDensity (vecMulVec ψ (star ψ)) :=
    ⟨posSemidef_vecMulVec_self_star _, by rw [trace_vecMulVec, dotProduct_comm, h.2.1]⟩
  have hb := bound_pair (h.1.1.pow t) hr.1 (density_le hr)
  rw [mul_vecMulVec, trace_vecMulVec, principal_power h, dotProduct_comm,
      dotProduct_smul, h.2.1, smul_eq_mul, mul_one, ← Complex.ofReal_pow,
      Complex.norm_of_nonneg (pow_nonneg (h0.le.trans (principal h h1)) t)] at hb
  exact (pow_le_pow_left₀ h0.le (principal h h1) t).trans hb

lemma contract (hO : O.IsHermitian) (hn : opNorm O ≤ 1) : O * O ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (Matrix.nonneg_iff_posSemidef.mpr (square hO))).mp
  exact (norm_mul_le _ _).trans (mul_le_one₀ hn (norm_nonneg _) hn)

lemma obs_aux (hh : ρ.PosSemidef) (hO : O.IsHermitian) (hn : opNorm O ≤ 1) :
    |(O * ρ).trace.re| ≤ ρ.trace.re := by
  have hle := (Complex.nonneg_iff.mp
    (positive_pair (Matrix.le_iff.mp (contract hO hn)) hh)).1
  have hi : (1 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := isHermitian_one
  have hplus := (Complex.nonneg_iff.mp (positive_pair (square (hi.add hO)) hh)).1
  have hminus := (Complex.nonneg_iff.mp (positive_pair (square (hi.sub hO)) hh)).1
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    trace_sub, trace_add, Complex.add_re, Complex.sub_re] at hplus hminus hle
  rw [abs_le]
  constructor <;> linarith only [hplus, hminus, hle]

noncomputable def complement (v : Fin d → ℂ) := (1 : Matrix (Fin d) (Fin d) ℂ) - vecMulVec v (star v)

lemma residual (h : IsGappedState ρ lam ψ mu) (t : ℕ) :
    complement ψ * ρ ^ t * complement ψ =
      ρ ^ t - ((lam ^ t : ℝ) : ℂ) • vecMulVec ψ (star ψ) := by
  let P := vecMulVec ψ (star ψ)
  have ha : ρ ^ t * P = ((lam ^ t : ℝ) : ℂ) • P := by
    unfold P
    rw [mul_vecMulVec, principal_power h, smul_vecMulVec, Complex.ofReal_pow]
  have hb := congrArg conjTranspose ha
  have hp : P.IsHermitian := (posSemidef_vecMulVec_self_star _).isHermitian
  rw [conjTranspose_mul, hp.eq, (h.1.1.pow t).isHermitian.eq, conjTranspose_smul, hp.eq,
    Complex.star_def, Complex.conj_ofReal] at hb
  have hpp : P * P = P := by
    unfold P
    rw [vecMulVec_mul_vecMulVec, h.2.1, one_smul]
  change (1 - P) * ρ ^ t * (1 - P) = ρ ^ t - _ • P
  rw [sub_mul, one_mul, hb, mul_sub, mul_one, sub_mul, ha, smul_mul_assoc, hpp, sub_self, sub_zero]

lemma residual_pos (h : IsGappedState ρ lam ψ mu) (t : ℕ) :
    (ρ ^ t - ((lam ^ t : ℝ) : ℂ) • vecMulVec ψ (star ψ)).PosSemidef := by
  have he : (complement ψ).IsHermitian :=
    isHermitian_one.sub (posSemidef_vecMulVec_self_star _).isHermitian
  rw [← residual h]
  simpa only [he.eq] using (h.1.1.pow t).conjTranspose_mul_mul_same (complement ψ)

lemma residual_trace (h : IsGappedState ρ lam ψ mu) (t : ℕ) :
    (ρ ^ t - ((lam ^ t : ℝ) : ℂ) • vecMulVec ψ (star ψ)).trace.re = moment ρ t - lam ^ t := by
  rw [trace_sub, trace_smul, trace_vecMulVec, dotProduct_comm, h.2.1, smul_eq_mul,
    mul_one, Complex.sub_re, Complex.ofReal_re]
  rfl

lemma gap_psd (h : IsGappedState ρ lam ψ mu) :
    (((lam - mu : ℝ) : ℂ) • complement ψ - (ρ - (lam : ℂ) • vecMulVec ψ (star ψ))).PosSemidef := by
  let Q := complement ψ
  have hq : Q.IsHermitian := isHermitian_one.sub (posSemidef_vecMulVec_self_star _).isHermitian
  have hid : Q * Q = Q := by
    unfold Q complement
    rw [sub_mul, one_mul, mul_sub, mul_one, vecMulVec_mul_vecMulVec, h.2.1, one_smul, sub_self, sub_zero]
  have he : Q * ρ * Q = ρ - (lam : ℂ) • vecMulVec ψ (star ψ) := by
    simpa only [pow_one] using residual h 1
  rw [← he, posSemidef_iff_dotProduct_mulVec]
  have hh : (((lam - mu : ℝ) : ℂ) • Q - Q * ρ * Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_mul, hq.eq, h.1.1.isHermitian.eq, Matrix.mul_assoc]
    simp
  refine ⟨hh, fun x => Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · have ho : star ψ ⬝ᵥ Q *ᵥ x = 0 := by
      unfold Q complement
      rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, h.2.1]
      simp
    have hg := h.2.2.2 _ ho
    rw [star_mulVec, hq.eq, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hid] at hg
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul]
    exact sub_nonneg.mpr hg
  · exact (hh.im_star_dotProduct_mulVec_self x).symm

lemma residual_bound (h : IsGappedState ρ lam ψ mu) (h1 : mu ≤ 1) (j : ℕ) :
    moment ρ (j+1) - lam ^ (j+1) ≤ (lam - mu) ^ j := by
  induction j with
  | zero =>
    have ht : moment ρ 1 = 1 := by simp [moment, h.1.2]
    have := (Complex.nonneg_iff.mp (h.1.1.dotProduct_mulVec_nonneg ψ)).1
    rw [h.2.2.1, dotProduct_smul, smul_eq_mul, h.2.1, mul_one, Complex.ofReal_re] at this
    simpa only [zero_add, pow_one, pow_zero, ht, sub_le_self_iff] using this
  | succ j ih =>
    have hpos := (Complex.nonneg_iff.mp (positive_pair (h.1.1.pow (j+1)) (gap_psd h))).1
    unfold complement at hpos
    rw [mul_sub, mul_smul_comm, mul_sub, mul_one, mul_sub, mul_smul_comm,
        mul_vecMulVec, principal_power h, smul_vecMulVec, ← pow_succ,
        trace_sub, trace_smul, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul,
        trace_vecMulVec, dotProduct_comm, h.2.1] at hpos
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_pow, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re] at hpos
    rw [pow_succ' _ (j+1), pow_succ' (lam - mu) j]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (principal h h1)))
    unfold moment
    exact sub_nonneg.mp hpos
end MomentEst

namespace MomentEst

lemma decay {lam mu η : ℝ} (hμ : 0 < mu) (hμ1 : mu ≤ 1) (hη : 0 < η)
    (hl : mu ≤ lam) (hl1 : lam ≤ 1) (j : ℕ)
    (ht : (1 - mu/3) ^ (j+1) ≤ mu * η / 6) :
    2 * (lam - mu) ^ j ≤ η * lam ^ (j+1) := by
  have h0 := hμ.trans_le hl
  have hstep : lam - mu ≤ (1 - mu / 3) * lam := by
    nlinarith [mul_le_mul_of_nonneg_left hl1 hμ.le]
  have h1 : 2 * (1 - mu / 3) ^ j ≤ η * lam := by
    rw [pow_succ] at ht
    nlinarith only [ht, mul_le_mul_of_nonneg_left
      (by linarith : 2 / 3 ≤ 1 - mu / 3) (pow_nonneg (by linarith : 0 ≤ 1 - mu / 3) j),
      mul_le_mul_of_nonneg_right hl hη.le, mul_pos hμ hη]
  calc
    _ ≤ 2 * ((1 - mu / 3) * lam) ^ j := by
      gcongr
    _ = 2 * (1 - mu / 3) ^ j * lam ^ j := by rw [mul_pow, mul_assoc]
    _ ≤ η * lam * lam ^ j := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0.le _)
    _ = _ := by rw [pow_succ' lam, mul_assoc]

lemma estimate {o p e a η : ℝ} (hp : 0 < p) (hη : 0 < η) (he : |e| ≤ 1)
    (hr : |o - a * e| ≤ p - a) (hc : 2 * (p - a) ≤ η * a) :
    |o / p - e| ≤ η := by
  have ha := (abs_nonneg _).trans hr
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [show o - p * e = (o - a * e) - (p - a) * e by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg ha]
  nlinarith [mul_le_mul_of_nonneg_left he ha, mul_nonneg hη.le ha]

end MomentEst
open MomentEst

theorem solution (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (mu η : ℝ) (t : ℕ)
    (O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hρ : IsGappedState ρ lam ψ mu)
    (hη0 : 0 < η) (hη1 : η < 1)
    (ht : ⌈Real.logb (1 - mu / 3) (mu * η / 6)⌉ ≤ (t : ℤ))
    (hO : O.IsHermitian) (hOn : opNorm O ≤ 1) :
    |obsMoment O ρ t / moment ρ t - expVal O ψ| ≤ η := by
  have hb : 0 < 1 - mu / 3 := by linarith
  have hb1 : 1 - mu / 3 < 1 := by linarith
  have harg : 0 < mu * η / 6 := by positivity
  have harg1 : mu * η / 6 < 1 := by nlinarith
  rw [Int.ceil_le, Int.cast_natCast] at ht
  have htpos := (Real.logb_pos_of_base_lt_one hb hb1 harg harg1).trans_le ht
  have hrate := Real.rpow_le_rpow_of_exponent_ge hb hb1.le ht
  rw [Real.rpow_logb hb hb1.ne harg, Real.rpow_natCast] at hrate
  have hl : lam ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (residual_pos hρ 1).trace_nonneg).1
    rw [residual_trace hρ, moment, pow_one, pow_one, hρ.1.2, Complex.one_re] at h
    exact sub_nonneg.mp h
  apply estimate (a := lam ^ t) ((pow_pos hmu0 t).trans_le (moment_lb hρ hmu0 hmu1 t)) hη0
  · have h := obs_aux (posSemidef_vecMulVec_self_star ψ) hO hOn
    rw [trace_vecMulVec, dotProduct_comm, hρ.2.1, Complex.one_re, mul_vecMulVec,
      trace_vecMulVec, dotProduct_comm] at h
    exact h
  · have h := obs_aux (residual_pos hρ t) hO hOn
    rw [residual_trace hρ, mul_sub, mul_smul_comm, mul_vecMulVec, trace_sub, trace_smul,
      trace_vecMulVec, dotProduct_comm, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h
    exact h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by exact_mod_cast htpos.ne')
    exact (mul_le_mul_of_nonneg_left (residual_bound hρ hmu1 j) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (decay hmu0 hmu1 hη0 (principal hρ hmu1) hl j hrate)
