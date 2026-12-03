-- Prove2me | solution 1 for ConstDepthUnitary.three_query_synthesis
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T21:05:35.456243+00:00
-- url     : https://prove2.me/submissions/0ce1e858-b100-4972-9a60-fef69e957d46
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a0.hex_70.Def_ConstDepthUnitary_IsTRS
import Definitions.hex_c7.hex_8c.Def_ConstDepthUnitary_EHat
import Definitions.hex_da.hex_ce.Def_ConstDepthUnitary_QHat
import Definitions.hex_a5.hex_2e.Def_ConstDepthUnitary_FHat
import Definitions.hex_c1.hex_86.Def_ConstDepthUnitary_GammaHat
import Definitions.hex_ed.hex_7a.Def_ConstDepthUnitary_GammaTilde
import Theorems.hex_01.hex_00.Thm_ConstDepthUnitary_gammaHat_sub_gammaTilde_le

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

attribute [default_instance 150] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace ConstDepthUnitary.ThreeQueryAux

open Matrix

theorem sqrt_spacing_sq {K : ℕ} (hK0 : 0 < K) :
    (K : ℝ) * (Real.sqrt (2 * Real.pi / K) * Real.sqrt (2 * Real.pi / K)) = 2 * Real.pi := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  rw [Real.mul_self_sqrt (by positivity)]
  field_simp

/-- One-dimensional character orthogonality on the grid. -/
theorem sum_grid_char {K : ℕ} (hK0 : 0 < K) (b b' : Fin K) :
    ∑ a : Fin K, Complex.exp (-Complex.I *
        ((alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ)) : ℝ) : ℂ)) =
      if b = b' then (K : ℂ) else 0 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  by_cases hbb : b = b'
  · subst hbb
    simp
  rw [if_neg hbb]
  set d : ℤ := ((b' : ℕ) : ℤ) - ((b : ℕ) : ℤ) with hd
  have hsq := sqrt_spacing_sq hK0
  set Δ := Real.sqrt (2 * Real.pi / K) with hΔ
  have hθ : ∀ a : Fin K, (alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ))
      : ℝ) = 2 * Real.pi / K * (((a : ℕ) : ℝ) - ((K : ℝ) - 1) / 2) * (d : ℝ) := by
    intro a
    have hΔ2 : Δ * Δ = 2 * Real.pi / K := Real.mul_self_sqrt (by positivity)
    calc (alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ)) : ℝ)
        = (((a : ℕ) : ℝ) - ((K : ℝ) - 1) / 2) * (((b' : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (Δ * Δ) := by
          simp only [alpha]; rw [← hΔ]; push_cast; ring
      _ = _ := by rw [hΔ2, hd]; push_cast; ring
  set x : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (d : ℂ) / K) with hx
  set C : ℂ := Complex.exp (Real.pi * Complex.I * ((K : ℂ) - 1) * (d : ℂ) / K) with hC
  have hterm : ∀ a : Fin K, Complex.exp (-Complex.I *
      ((alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ)) : ℝ) : ℂ)) =
      C * x ^ (a : ℕ) := by
    intro a
    rw [hθ, hx, hC, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => x ^ i) K]
  have hx1 : x ≠ 1 := by
    intro h1
    rw [hx, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    have hπI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((-d : ℤ) : ℂ) = ((n * K : ℤ) : ℂ) := by
      push_cast
      field_simp at hn
      linear_combination hn
    have h3 : -d = n * K := by exact_mod_cast h2
    have hb1 := b.2
    have hb2 := b'.2
    have hdne : d ≠ 0 := by
      intro h0; apply hbb; ext; omega
    have hlt : -(K : ℤ) < d ∧ d < K := by omega
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with h | h
      · nlinarith
      · nlinarith
    rw [hn0, zero_mul] at h3
    omega
  rw [geom_sum_eq hx1]
  have hxK : x ^ K = 1 := by
    rw [hx, ← Complex.exp_nat_mul]
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    rw [show (K : ℂ) * (-(2 * Real.pi * Complex.I) * (d : ℂ) / K) =
        ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hxK, sub_self, zero_div, mul_zero]

theorem FHat_orth {N K : ℕ} (hK0 : 0 < K) (w w' : Fin N → Fin K) :
    ∑ u, star (FHat N K u w) * FHat N K u w' = if w = w' then 1 else 0 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  set c : ℝ := (K : ℝ) ^ (-(N : ℝ) / 2) with hc
  have hcc : c * c = ((K : ℝ) ^ N)⁻¹ := by
    rw [hc, ← Real.rpow_add hK, show -(N : ℝ) / 2 + -(N : ℝ) / 2 = -(N : ℝ) by ring,
      Real.rpow_neg hK.le, Real.rpow_natCast]
  have hpt : ∀ u : Fin N → Fin K, star (FHat N K u w) * FHat N K u w' =
      ((c * c : ℝ) : ℂ) * ∏ j, Complex.exp (-Complex.I *
        ((alpha K ((u j : ℕ) : ℤ) * (alpha K ((w' j : ℕ) : ℤ) - alpha K ((w j : ℕ) : ℤ)) : ℝ) : ℂ)) := by
    intro u
    simp only [FHat, Matrix.of_apply, star_mul', ← hc]
    rw [← Complex.exp_sum, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [show (((c * c : ℝ)) : ℂ) = (c : ℂ) * c by push_cast; ring]
    rw [show ∀ p q r s : ℂ, p * Complex.exp q * (r * Complex.exp s) = (p * r) * Complex.exp (q + s)
      by intros; rw [Complex.exp_add]; ring]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, dotProduct, alphaVec]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (j : Fin N) (a : Fin K) => Complex.exp (-Complex.I *
        ((alpha K ((a : ℕ) : ℤ) * (alpha K ((w' j : ℕ) : ℤ) - alpha K ((w j : ℕ) : ℤ)) : ℝ) : ℂ)))]
  simp_rw [sum_grid_char hK0]
  have hprod : (∏ j : Fin N, if w j = w' j then (K : ℂ) else 0) =
      if w = w' then (K : ℂ) ^ N else 0 := by
    by_cases h : w = w'
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  rw [hprod, hcc]
  split_ifs
  · push_cast
    have : (K : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hK0.ne')
    field_simp
  · simp

theorem FHat_unitary {N K : ℕ} (hK0 : 0 < K) : Matrix.conjTranspose (FHat N K) * FHat N K = 1 := by
  ext w w'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  exact FHat_orth hK0 w w'

end ConstDepthUnitary.ThreeQueryAux



namespace ConstDepthUnitary.ThreeQueryAux

open Matrix

variable {K : ℕ}

theorem alpha_rev (hK0 : 0 < K) (a : Fin K) :
    alpha K (((Fin.rev a : Fin K) : ℕ) : ℤ) = -alpha K ((a : ℕ) : ℤ) := by
  unfold alpha
  rw [Fin.val_rev]
  have ha : (a : ℕ) + 1 ≤ K := a.isLt
  push_cast [Nat.cast_sub ha]
  ring

theorem alpha_ne_zero (hK : Even K) (hK0 : 0 < K) (a : Fin K) : alpha K ((a : ℕ) : ℤ) ≠ 0 := by
  unfold alpha
  apply mul_ne_zero
  · intro h
    obtain ⟨r, hr⟩ := hK
    have h2 : (2 * (a : ℕ) : ℝ) = (K : ℝ) - 1 := by push_cast at h ⊢; linarith
    have h3 : 2 * (a : ℕ) + 1 = K := by
      have : (2 * (a : ℕ) + 1 : ℝ) = K := by linarith
      exact_mod_cast this
    omega
  · apply Real.sqrt_ne_zero'.mpr
    have : (0 : ℝ) < K := by exact_mod_cast hK0
    positivity

/-- A generic two-vector family `h_b(a) = α(a)^b f(a) / √(Σ α^{2b} f²)`, `b = 0, 1`. -/
theorem gen_orth (hK : Even K) (hK0 : 0 < K) (f : Fin K → ℝ) (hf : ∀ a, 0 < f a)
    (hsym : ∀ a, f (Fin.rev a) = f a) (b b' : ℕ) (hb : b ≤ 1) (hb' : b' ≤ 1) :
    ∑ a : Fin K, (alpha K ((a : ℕ) : ℤ) ^ b * f a /
        Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * b) * f a ^ 2)) *
      (alpha K ((a : ℕ) : ℤ) ^ b' * f a /
        Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * b') * f a ^ 2)) =
      if b = b' then 1 else 0 := by
  have hpos : ∀ c : ℕ, 0 < ∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * c) * f a ^ 2 := by
    intro c
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK0⟩, Finset.mem_univ _⟩
    apply Finset.sum_pos _ hne
    intro a _
    have h1 := sq_pos_of_ne_zero (alpha_ne_zero hK hK0 a)
    have h2 := hf a
    rw [pow_mul]
    exact mul_pos (pow_pos h1 c) (by positivity)
  by_cases hbb : b = b'
  · subst hbb
    rw [if_pos rfl]
    set n := ∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * b) * f a ^ 2
    have hn := hpos b
    have e : ∀ a : Fin K, (alpha K ((a : ℕ) : ℤ) ^ b * f a / Real.sqrt n) *
        (alpha K ((a : ℕ) : ℤ) ^ b * f a / Real.sqrt n) =
        alpha K ((a : ℕ) : ℤ) ^ (2 * b) * f a ^ 2 / n := by
      intro a
      rw [div_mul_div_comm, Real.mul_self_sqrt hn.le]
      ring
    simp only [e, ← Finset.sum_div]
    exact div_self hn.ne'
  · rw [if_neg hbb]
    have hsum : ∑ a : Fin K, alpha K ((a : ℕ) : ℤ) * f a ^ 2 = 0 := by
      have e := Equiv.sum_comp (Fin.revPerm (n := K)) (fun a : Fin K => alpha K ((a : ℕ) : ℤ) * f a ^ 2)
      simp only [Fin.revPerm_apply, alpha_rev hK0, hsym, neg_mul, Finset.sum_neg_distrib] at e
      linarith
    have : (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : ∀ a : Fin K, (alpha K ((a : ℕ) : ℤ) ^ 0 * f a /
          Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 0) * f a ^ 2)) *
          (alpha K ((a : ℕ) : ℤ) ^ 1 * f a /
          Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 1) * f a ^ 2)) =
          (alpha K ((a : ℕ) : ℤ) * f a ^ 2) *
            (Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 0) * f a ^ 2) *
             Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 1) * f a ^ 2))⁻¹ := by
        intro a; field_simp
      simp only [e, ← Finset.sum_mul, hsum, zero_mul]
    · have e : ∀ a : Fin K, (alpha K ((a : ℕ) : ℤ) ^ 1 * f a /
          Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 1) * f a ^ 2)) *
          (alpha K ((a : ℕ) : ℤ) ^ 0 * f a /
          Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 0) * f a ^ 2)) =
          (alpha K ((a : ℕ) : ℤ) * f a ^ 2) *
            (Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 1) * f a ^ 2) *
             Real.sqrt (∑ a : Fin K, alpha K ((a : ℕ) : ℤ) ^ (2 * 0) * f a ^ 2))⁻¹ := by
        intro a; field_simp
      simp only [e, ← Finset.sum_mul, hsum, zero_mul]

end ConstDepthUnitary.ThreeQueryAux

namespace ConstDepthUnitary.ThreeQueryAux

open Matrix

variable {K : ℕ}

theorem exp_sq_half (y : ℝ) : Real.exp (-y ^ 2 / 2) ^ 2 = Real.exp (-y ^ 2) := by
  rw [sq (Real.exp _), ← Real.exp_add]; ring_nf

theorem exp_sq_quarter (y : ℝ) : Real.exp (-y ^ 2 / 4) ^ 2 = Real.exp (-y ^ 2 / 2) := by
  rw [sq (Real.exp _), ← Real.exp_add]; ring_nf

theorem hHat_orth (hK : Even K) (hK0 : 0 < K) (b b' : ℕ) (hb : b ≤ 1) (hb' : b' ≤ 1) :
    ∑ a : Fin K, hHat K b a * hHat K b' a = if b = b' then 1 else 0 := by
  have := gen_orth hK hK0 (fun a => Real.exp (-(alpha K ((a : ℕ) : ℤ)) ^ 2 / 2))
    (fun a => Real.exp_pos _) (fun a => by simp only [alpha_rev hK0, neg_sq]) b b' hb hb'
  simp only [exp_sq_half] at this
  exact this

theorem hTilde_orth (hK : Even K) (hK0 : 0 < K) (b b' : ℕ) (hb : b ≤ 1) (hb' : b' ≤ 1) :
    ∑ a : Fin K, hTilde K b a * hTilde K b' a = if b = b' then 1 else 0 := by
  have := gen_orth hK hK0 (fun a => Real.exp (-(alpha K ((a : ℕ) : ℤ)) ^ 2 / 4))
    (fun a => Real.exp_pos _) (fun a => by simp only [alpha_rev hK0, neg_sq]) b b' hb hb'
  simp only [exp_sq_quarter] at this
  exact this

theorem prod_iso {N : ℕ} (h : ℕ → Fin K → ℝ)
    (horth : ∀ b b', b ≤ 1 → b' ≤ 1 → ∑ a, h b a * h b' a = if b = b' then 1 else 0) :
    (Matrix.of fun (v : Fin N → Fin K) (x : Fin N) =>
        ((∏ z : Fin N, h (if z = x then 1 else 0) (v z) : ℝ) : ℂ))ᴴ *
      (Matrix.of fun (v : Fin N → Fin K) (x : Fin N) =>
        ((∏ z : Fin N, h (if z = x then 1 else 0) (v z) : ℝ) : ℂ)) = 1 := by
  ext x y
  rw [mul_apply, one_apply]
  simp only [conjTranspose_apply, of_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun z a => h (if z = x then 1 else 0) a * h (if z = y then 1 else 0) a)]
  rw [Finset.prod_congr rfl (fun z _ => horth (if z = x then 1 else 0) (if z = y then 1 else 0)
    (by split_ifs <;> omega) (by split_ifs <;> omega))]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [Ne.symm hxy, hxy]

theorem EHat_iso {N : ℕ} (hK : Even K) (hK0 : 0 < K) : (EHat N K)ᴴ * EHat N K = 1 :=
  prod_iso (hHat K) (hHat_orth hK hK0)

theorem ETilde_iso {N : ℕ} (hK : Even K) (hK0 : 0 < K) : (ETilde N K)ᴴ * ETilde N K = 1 :=
  prod_iso (hTilde K) (hTilde_orth hK hK0)

end ConstDepthUnitary.ThreeQueryAux



namespace ConstDepthUnitary.ThreeQueryAux

open Matrix

variable {N K : ℕ}

theorem exp_I_star_mul (c t : ℝ) :
    star (Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))) * Complex.exp ((c : ℂ) * Complex.I * (t : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show (c : ℂ) * -Complex.I * t + c * Complex.I * t = 0 by ring, Complex.exp_zero]

theorem QHat_iso (S : Matrix (Fin N) (Fin N) ℝ) : (QHat K S)ᴴ * QHat K S = 1 := by
  unfold QHat
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext v
  simp only [Pi.star_apply]
  have := exp_I_star_mul (1 / 2) (quadForm K S v)
  push_cast at this
  exact this

theorem QHatInvSqrt_iso (S : Matrix (Fin N) (Fin N) ℝ) :
    (QHatInvSqrt K S)ᴴ * QHatInvSqrt K S = 1 := by
  unfold QHatInvSqrt
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext v
  simp only [Pi.star_apply]
  have := exp_I_star_mul (-(1 / 4)) (quadForm K S v)
  push_cast at this
  exact this

theorem RQR (S : Matrix (Fin N) (Fin N) ℝ) :
    QHatInvSqrt K S * QHat K S * QHatInvSqrt K S = 1 := by
  unfold QHatInvSqrt QHat
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext v
  rw [← Complex.exp_add, ← Complex.exp_add]
  rw [show -(1 / 4 : ℂ) * Complex.I * (quadForm K S v : ℂ) + 1 / 2 * Complex.I * (quadForm K S v : ℂ) +
    -(1 / 4 : ℂ) * Complex.I * (quadForm K S v : ℂ) = 0 by ring, Complex.exp_zero]

theorem FHat_transpose : (FHat N K)ᵀ = FHat N K := by
  ext w u
  simp [FHat, transpose_apply, dotProduct_comm]

theorem real_conjTranspose {m n : Type} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = (A.map Complex.ofReal)ᵀ := by
  ext i j; simp [conjTranspose_apply, transpose_apply]

theorem EHat_conjTranspose : (EHat N K)ᴴ = (EHat N K)ᵀ := by
  ext i j; simp [EHat, conjTranspose_apply, transpose_apply]

theorem ETilde_conjTranspose : (ETilde N K)ᴴ = (ETilde N K)ᵀ := by
  ext i j; simp [ETilde, conjTranspose_apply, transpose_apply]

theorem map_ofReal_mul (A B : Matrix (Fin N) (Fin N) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem rootMinusIS_sq (S : Matrix (Fin N) (Fin N) ℝ) (hS : S * S = 1) :
    rootMinusIS S * rootMinusIS S = -Complex.I • S.map Complex.ofReal := by
  have hS' : S.map Complex.ofReal * S.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hS]; simp
  have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  unfold rootMinusIS
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  set T := S.map Complex.ofReal
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS', Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
    Complex.I_mul_I]
  module

theorem rootMinusIS_iso (S : Matrix (Fin N) (Fin N) ℝ) (hsym : S.IsSymm) (hS : S * S = 1) :
    (rootMinusIS S)ᴴ * rootMinusIS S = 1 := by
  have hS' : S.map Complex.ofReal * S.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hS]; simp
  have hH : (S.map Complex.ofReal)ᴴ = S.map Complex.ofReal := by
    rw [real_conjTranspose, ← Matrix.transpose_map, hsym.eq]
  have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  unfold rootMinusIS
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS', Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
    show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg]]
  module

theorem rootMinusIS_transpose (S : Matrix (Fin N) (Fin N) ℝ) (hsym : S.IsSymm) :
    (rootMinusIS S)ᵀ = rootMinusIS S := by
  unfold rootMinusIS
  rw [transpose_smul, transpose_sub, transpose_smul, transpose_one, ← Matrix.transpose_map, hsym.eq]

end ConstDepthUnitary.ThreeQueryAux



namespace ConstDepthUnitary.ThreeQueryAux

open Matrix

variable {N K : ℕ}

theorem GammaTilde_iso (hK : Even K) (hK0 : 0 < K) (S : Matrix (Fin N) (Fin N) ℝ) (h : IsTRS S) :
    (GammaTilde K S)ᴴ * GammaTilde K S = 1 := by
  unfold GammaTilde
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (QHatInvSqrt K S)ᴴ, QHatInvSqrt_iso, Matrix.one_mul,
    ← Matrix.mul_assoc (ETilde N K)ᴴ, ETilde_iso hK hK0, Matrix.one_mul,
    rootMinusIS_iso S h.1 h.2.1]

theorem GammaTilde_quad (hK : Even K) (hK0 : 0 < K) (S : Matrix (Fin N) (Fin N) ℝ) (h : IsTRS S) :
    (GammaTilde K S)ᵀ * QHat K S * GammaTilde K S = -Complex.I • S.map Complex.ofReal := by
  unfold GammaTilde
  have hRt : (QHatInvSqrt K S)ᵀ = QHatInvSqrt K S := by unfold QHatInvSqrt; exact diagonal_transpose _
  simp only [transpose_mul, hRt, rootMinusIS_transpose S h.1, ← ETilde_conjTranspose]
  have h1 : ∀ X : Matrix (Fin N → Fin K) (Fin N) ℂ,
      QHatInvSqrt K S * (QHat K S * (QHatInvSqrt K S * X)) = X := by
    intro X; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, RQR, Matrix.one_mul]
  have h2 : ∀ X : Matrix (Fin N) (Fin N) ℂ, (ETilde N K)ᴴ * (ETilde N K * X) = X := by
    intro X; rw [← Matrix.mul_assoc, ETilde_iso hK hK0, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [h1, h2, rootMinusIS_sq S h.2.1]

theorem GammaHat_iso (hK : Even K) (hK0 : 0 < K) (S : Matrix (Fin N) (Fin N) ℝ) :
    (GammaHat K S)ᴴ * GammaHat K S = 1 := by
  unfold GammaHat
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (FHat N K)ᴴ, FHat_unitary hK0, Matrix.one_mul,
    ← Matrix.mul_assoc (QHat K S)ᴴ, QHat_iso, Matrix.one_mul, EHat_iso hK hK0]

theorem GammaHat_quad (S : Matrix (Fin N) (Fin N) ℝ) :
    (GammaHat K S)ᵀ * QHat K S * GammaHat K S =
      (EHat N K)ᴴ * QHat K S * FHat N K * QHat K S * FHat N K * QHat K S * EHat N K := by
  unfold GammaHat
  have hQt : (QHat K S)ᵀ = QHat K S := by unfold QHat; exact diagonal_transpose _
  simp only [transpose_mul, hQt, FHat_transpose, ← EHat_conjTranspose, Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator

theorem norm_le_one_of_isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  by_cases hn : IsEmpty n
  · have : A = 0 := by ext i j; exact (hn.false j).elim
    rw [this, norm_zero]; exact zero_le_one
  · rw [not_isEmpty_iff] at hn
    have h1 : ‖(1 : Matrix n n ℂ)‖ = 1 := by
      haveI : Nonempty n := hn
      exact CStarRing.norm_one
    nlinarith [norm_nonneg A]

theorem norm_map_star_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A.map star‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have key : ∀ v : n → ℂ, ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ n)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by
    intro v; simp [EuclideanSpace.norm_eq]
  have key' : ∀ v : m → ℂ, ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ m)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ := by
    intro v; simp [EuclideanSpace.norm_eq]
  have e : (A.map star) *ᵥ (WithLp.ofLp x) = star (A *ᵥ star (WithLp.ofLp x)) := by
    funext i; simp [mulVec, dotProduct, star_sum]
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply]
  rw [e, key']
  have := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (star (WithLp.ofLp x)))
  simp only [EuclideanSpace.equiv, WithLp.ofLp_toLp] at this
  calc _ ≤ ‖A‖ * ‖(WithLp.toLp 2 (star (WithLp.ofLp x)) : EuclideanSpace ℂ n)‖ := this
    _ = ‖A‖ * ‖x‖ := by rw [key]

theorem norm_transpose_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  have : Aᵀ = (A.map star)ᴴ := by ext i j; simp [conjTranspose_apply]
  rw [this, Matrix.l2_opNorm_conjTranspose]
  exact norm_map_star_le A

end ConstDepthUnitary.ThreeQueryAux



namespace ConstDepthUnitary.ThreeQueryAux

open Matrix
open scoped Matrix.Norms.L2Operator

variable {N K : ℕ}

theorem main_bound (hK : Even K) (hK0 : 0 < K) (S : Matrix (Fin N) (Fin N) ℝ) (h : IsTRS S) :
    ‖S.map Complex.ofReal -
        Complex.I • ((EHat N K)ᴴ * QHat K S * FHat N K * QHat K S * FHat N K * QHat K S * EHat N K)‖ ≤
      2 * ‖GammaHat K S - GammaTilde K S‖ ∧
    ‖S.map Complex.ofReal -
        Complex.I • ((EHat N K)ᴴ * QHat K S * FHat N K * QHat K S * FHat N K * QHat K S * EHat N K)‖ ≤ 2 := by
  rw [← GammaHat_quad]
  set G := GammaHat K S
  set Γ := GammaTilde K S
  set Q := QHat K S
  have hS : S.map Complex.ofReal = Complex.I • (Γᵀ * Q * Γ) := by
    rw [GammaTilde_quad hK hK0 S h, smul_smul]; simp
  have nG : ‖G‖ ≤ 1 := norm_le_one_of_isometry _ (GammaHat_iso hK hK0 S)
  have nΓ : ‖Γ‖ ≤ 1 := norm_le_one_of_isometry _ (GammaTilde_iso hK hK0 S h)
  have nQ : ‖Q‖ ≤ 1 := norm_le_one_of_isometry _ (QHat_iso S)
  have nΓt : ‖Γᵀ‖ ≤ 1 := (norm_transpose_le Γ).trans nΓ
  have nGt : ‖Gᵀ‖ ≤ 1 := (norm_transpose_le G).trans nG
  have hI : ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Complex.I • X‖ = ‖X‖ := by
    intro X; rw [norm_smul, Complex.norm_I, one_mul]
  have tri : ∀ (A : Matrix (Fin N) (Fin N → Fin K) ℂ) (B : Matrix (Fin N → Fin K) (Fin N) ℂ),
      ‖A * Q * B‖ ≤ ‖A‖ * ‖Q‖ * ‖B‖ := by
    intro A B
    calc ‖A * Q * B‖ ≤ ‖A * Q‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A‖ * ‖Q‖ * ‖B‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
  constructor
  · rw [hS, ← smul_sub, hI]
    have e : Γᵀ * Q * Γ - Gᵀ * Q * G = Γᵀ * Q * (Γ - G) + (Γ - G)ᵀ * Q * G := by
      rw [Matrix.mul_sub, transpose_sub, Matrix.sub_mul, Matrix.sub_mul]; abel
    rw [e]
    have d := norm_sub_rev G Γ
    have t1 := tri Γᵀ (Γ - G)
    have t2 := tri (Γ - G)ᵀ G
    have t3 := norm_transpose_le (Γ - G)
    have p1 := norm_nonneg (Γ - G)
    have p2 := norm_nonneg Q
    have p3 := norm_nonneg Γᵀ
    have p4 := norm_nonneg (Γ - G)ᵀ
    calc _ ≤ ‖Γᵀ * Q * (Γ - G)‖ + ‖(Γ - G)ᵀ * Q * G‖ := norm_add_le _ _
      _ ≤ ‖Γᵀ‖ * ‖Q‖ * ‖Γ - G‖ + ‖(Γ - G)ᵀ‖ * ‖Q‖ * ‖G‖ := add_le_add t1 t2
      _ ≤ 1 * 1 * ‖Γ - G‖ + ‖Γ - G‖ * 1 * 1 := by gcongr
      _ = 2 * ‖G - Γ‖ := by rw [d]; ring
  · have nS : ‖S.map Complex.ofReal‖ ≤ 1 := by
      rw [hS, hI]
      calc _ ≤ ‖Γᵀ‖ * ‖Q‖ * ‖Γ‖ := tri _ _
        _ ≤ 1 * 1 * 1 := by gcongr <;> simp [nΓt, nQ, nΓ, norm_nonneg]
        _ = 1 := by ring
    have nT : ‖Complex.I • (Gᵀ * Q * G)‖ ≤ 1 := by
      rw [hI]
      calc _ ≤ ‖Gᵀ‖ * ‖Q‖ * ‖G‖ := tri _ _
        _ ≤ 1 * 1 * 1 := by gcongr <;> simp [nGt, nQ, nG, norm_nonneg]
        _ = 1 := by ring
    calc _ ≤ ‖S.map Complex.ofReal‖ + ‖Complex.I • (Gᵀ * Q * G)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add nS nT
      _ = 2 := by norm_num

end ConstDepthUnitary.ThreeQueryAux



namespace ConstDepthUnitary.ThreeQueryAux

/-- `K^{3/4} e^{−πK/16} ≤ 6` for `K ≥ 1`. -/
theorem poly_exp_le (K : ℝ) (hK : 1 ≤ K) : K ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 16) ≤ 6 := by
  have h1 : K ^ (3 / 4 : ℝ) ≤ K := by
    calc K ^ (3 / 4 : ℝ) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
      _ = K := Real.rpow_one K
  have h2 : Real.pi * K / 16 + 1 ≤ Real.exp (Real.pi * K / 16) := Real.add_one_le_exp _
  have hp : 3 < Real.pi := Real.pi_gt_three
  have he : 0 < Real.exp (-Real.pi * K / 16) := Real.exp_pos _
  have hm : Real.exp (-Real.pi * K / 16) * Real.exp (Real.pi * K / 16) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hK0 : 0 ≤ K ^ (3 / 4 : ℝ) := by positivity
  calc K ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 16) ≤ K * Real.exp (-Real.pi * K / 16) := by gcongr
    _ ≤ 6 := by nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem exp_eighth (K : ℝ) :
    Real.exp (-Real.pi * K / 8) = Real.exp (-Real.pi * K / 16) * Real.exp (-Real.pi * K / 16) := by
  rw [← Real.exp_add]; ring_nf

/-- The tail estimate behind the second part of Theorem 5.1. -/
theorem tail_estimate (A : ℝ) (hA : 0 ≤ A) (j : ℕ) (hj : 6 * A * (1 / 2) ^ j ≤ 1) (N K : ℕ) (ε : ℝ)
    (hN : 2 ≤ N) (hε : 0 < ε) (hε2 : ε ^ 2 < 2) (hK : 1 ≤ K)
    (hL : 16 * (2 * (j + 1) : ℕ) / Real.pi * Real.log (N / ε) ≤ K) :
    A * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 8) ≤ ε ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : 0 < Real.pi := Real.pi_pos
  set r := ε / N with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 ≤ 1 / 2 := by
    rw [hr, div_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- `e^{−πK/16} ≤ r^{2(j+1)}`
  have hlog : Real.log (N / ε) = -Real.log r := by
    rw [hr, ← Real.log_inv, inv_div]
  set m : ℕ := 2 * (j + 1)
  have hexp : Real.exp (-Real.pi * K / 16) ≤ r ^ m := by
    have : -Real.pi * K / 16 ≤ m * Real.log r := by
      rw [hlog] at hL
      have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ Real.pi / 16)
      field_simp at this
      nlinarith
    calc Real.exp (-Real.pi * K / 16) ≤ Real.exp (m * Real.log r) := Real.exp_le_exp.mpr this
      _ = r ^ m := by rw [Real.exp_nat_mul, Real.exp_log hr0]
  have hrm : r ^ m ≤ (1 / 2) ^ j * r ^ 2 := by
    have e : r ^ m = (r ^ 2) ^ j * r ^ 2 := by simp only [m]; ring
    rw [e]
    gcongr
  have hNr : (N : ℝ) ^ (3 / 2 : ℝ) * r ^ 2 ≤ ε ^ 2 := by
    have h1 : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h1
    calc (N : ℝ) ^ (3 / 2 : ℝ) * r ^ 2 ≤ (N : ℝ) ^ 2 * r ^ 2 := by gcongr
      _ = ε ^ 2 := by rw [hr, div_pow]; field_simp
  have hp1 := poly_exp_le K hK'
  have he : 0 ≤ Real.exp (-Real.pi * K / 16) := (Real.exp_pos _).le
  have hN32 : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hK34 : 0 ≤ (K : ℝ) ^ (3 / 4 : ℝ) := by positivity
  rw [exp_eighth]
  calc A * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) *
        (Real.exp (-Real.pi * K / 16) * Real.exp (-Real.pi * K / 16)) =
        A * ((K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 16)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-Real.pi * K / 16)) := by ring
    _ ≤ A * 6 * ((N : ℝ) ^ (3 / 2 : ℝ) * ((1 / 2) ^ j * r ^ 2)) := by
        gcongr
        exact hexp.trans hrm
    _ = (6 * A * (1 / 2) ^ j) * ((N : ℝ) ^ (3 / 2 : ℝ) * r ^ 2) := by ring
    _ ≤ 1 * ε ^ 2 := by
        apply mul_le_mul hj hNr (by positivity) zero_le_one
    _ = ε ^ 2 := one_mul _

end ConstDepthUnitary.ThreeQueryAux



open ConstDepthUnitary ConstDepthUnitary.ThreeQueryAux in
open scoped Matrix Matrix.Norms.L2Operator in
theorem solution :
    (∃ C : ℝ, ∀ (N K : ℕ) (S : Matrix (Fin N) (Fin N) ℝ), Even K → 0 < K → IsTRS S →
      ‖S.map Complex.ofReal -
          Complex.I • ((EHat N K)ᴴ * QHat K S * FHat N K * QHat K S * FHat N K * QHat K S * EHat N K)‖ ≤
        C * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 8)) ∧
    (∃ C₀ : ℝ, ∀ (N K : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ), Even K → 0 < K → IsTRS S → 0 < ε →
      C₀ * Real.log ((N : ℝ) / ε) ≤ K →
      ‖S.map Complex.ofReal -
          Complex.I • ((EHat N K)ᴴ * QHat K S * FHat N K * QHat K S * FHat N K * QHat K S * EHat N K)‖ ≤
        ε ^ 2) := by
  obtain ⟨C, hC⟩ := gammaHat_sub_gammaTilde_le
  have part1 : ∀ (N K : ℕ) (S : Matrix (Fin N) (Fin N) ℝ), Even K → 0 < K → IsTRS S →
      ‖S.map Complex.ofReal -
          Complex.I • ((EHat N K)ᴴ * QHat K S * FHat N K * QHat K S * FHat N K * QHat K S * EHat N K)‖ ≤
        2 * C * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 8) := by
    intro N K S hK hK0 h
    have h1 := (main_bound hK hK0 S h).1
    have h2 := hC N K S hK hK0 h
    calc _ ≤ 2 * ‖GammaHat K S - GammaTilde K S‖ := h1
      _ ≤ 2 * (C * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 8)) := by
          gcongr
      _ = _ := by ring
  refine ⟨⟨2 * C, part1⟩, ?_⟩
  set A := max (2 * C) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 6 * A * (1 / 2) ^ j ≤ 1 := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (6 * A + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨j, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hj
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    nlinarith
  refine ⟨16 * (2 * (j + 1) : ℕ) / Real.pi, ?_⟩
  intro N K S ε hK hK0 h hε hL
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · have e : S.map Complex.ofReal -
          Complex.I • ((EHat 0 K)ᴴ * QHat K S * FHat 0 K * QHat K S * FHat 0 K * QHat K S * EHat 0 K) = 0 :=
        Subsingleton.elim _ _
      rw [e, norm_zero]; positivity
    · exfalso
      obtain ⟨_, hSS, htr⟩ := h
      have h0 : S 0 0 = 0 := by simpa [Matrix.trace] using htr
      have := congrFun (congrFun hSS 0) 0
      simp [Matrix.mul_apply, h0] at this
  · by_cases hε2 : ε ^ 2 < 2
    · calc _ ≤ 2 * C * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 8) :=
            part1 N K S hK hK0 h
        _ ≤ A * (N : ℝ) ^ (3 / 2 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-Real.pi * K / 8) := by
            gcongr; exact le_max_left _ _
        _ ≤ ε ^ 2 := tail_estimate A hA0 j hj N K ε hN hε hε2 hK0 hL
    · push_neg at hε2
      exact (main_bound hK hK0 S h).2.trans hε2
