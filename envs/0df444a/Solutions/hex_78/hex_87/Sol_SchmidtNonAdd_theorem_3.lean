-- Prove2me | solution 1 for SchmidtNonAdd.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:49:13.780073+00:00
-- url     : https://prove2.me/submissions/3020e9ec-0804-4262-b673-5a1ebcd4ed29

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Theorems.hex_85.hex_05.Thm_SchmidtNonAdd_proposition_1
import Theorems.hex_41.hex_56.Thm_SchmidtNonAdd_lemma_1

open Filter Topology SchmidtNonAdd
open scoped Matrix ComplexOrder

noncomputable section

private lemma proj_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [proj, Matrix.conjTranspose_apply, mul_comm]
  · intro x
    let z : ℂ := ∑ j, star (v j) * x j
    have hmul : star x ⬝ᵥ (proj v) *ᵥ x = star z * z := by
      simp only [z, dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hmul, Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_zero, ← Complex.ofReal_pow, Complex.real_le_real]
    exact sq_nonneg _

private lemma sum_exp_int_mul {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    ∑ t : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((t : ℕ) : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  have hpow : ∀ t : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((t : ℕ) : ℂ) / (n : ℂ)) =
      ζ ^ (t : ℕ) := by
    intro t
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_n : ζ ^ n = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hdvd : (n : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have harg : 2 * Real.pi * Complex.I * (((n : ℤ) * q : ℤ) : ℂ) / (n : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      simp only [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrew : 2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
          ((m : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      rw [hrew] at hq
      have h2 : (m : ℂ) / (n : ℂ) = (q : ℂ) := mul_right_cancel₀ hpi hq
      have h3 : (m : ℂ) = (q : ℂ) * (n : ℂ) := (div_eq_iff hn_ne).mp h2
      have h4 : m = q * (n : ℤ) := by exact_mod_cast h3
      exact hdvd ⟨q, by linarith⟩
    have hgeom : (ζ - 1) * ∑ t : Fin n, ζ ^ (t : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) n, mul_comm, geom_sum_mul, hζ_n, sub_self]
    simp only [hdvd, ↓reduceIte]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma isDensityMatrix_rhoD (d : ℕ) (hd : 1 ≤ d) :
    QAlgorithms.IsDensityMatrix (rhoD d) := by
  refine ⟨?_, ?_⟩
  · unfold rhoD
    have hsum_psd : (∑ k : Fin d, proj (phiK d k)).PosSemidef :=
      Finset.sum_induction (fun k => proj (phiK d k)) Matrix.PosSemidef
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun k _ => proj_posSemidef _)
    have hnn : (0 : ℂ) ≤ ((1 / d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_zero, Complex.real_le_real]
      positivity
    exact hsum_psd.smul hnn
  · have htr_phi : ∀ k : Fin d, (proj (phiK d k)).trace = 1 := by
      intro k
      simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, Fintype.sum_sum_type, phiK]
      have h1 : ∑ i : Fin d,
          (if i = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0) *
          star (if i = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0) =
          (((d : ℝ) + 1)⁻¹ : ℂ) := by
        have hterm : ∀ i : Fin d,
            (if i = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0) *
            star (if i = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0) =
            if i = k then (((d : ℝ) + 1)⁻¹ : ℂ) else 0 := by
          intro i
          by_cases h : i = k
          · simp only [h, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            have hr : (1 / Real.sqrt (d + 1)) * (1 / Real.sqrt (d + 1)) = ((d : ℝ) + 1)⁻¹ := by
              rw [one_div, ← mul_inv, Real.mul_self_sqrt (by positivity)]
            exact_mod_cast hr
          · simp [h]
        simp_rw [hterm]
        simp
      have h2 : ∑ j : Fin d,
          (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) *
          star (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) =
          (d : ℂ) * (((d : ℝ) + 1)⁻¹ : ℂ) := by
        have hterm : ∀ j : Fin d,
            (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) *
            star (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) =
            (((d : ℝ) + 1)⁻¹ : ℂ) := by
          intro j
          rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          have hconj : starRingEnd ℂ (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) =
              (2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d := by
            simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
          rw [hconj]
          have hexp : Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) *
              Complex.exp ((2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) = 1 := by
            rw [← Complex.exp_add]
            have : -(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d +
                (2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d = 0 := by ring
            rw [this, Complex.exp_zero]
          have hr : ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) =
              (((d : ℝ) + 1)⁻¹ : ℂ) := by
            have h' : (1 / Real.sqrt (d + 1)) * (1 / Real.sqrt (d + 1)) = ((d : ℝ) + 1)⁻¹ := by
              rw [one_div, ← mul_inv, Real.mul_self_sqrt (by positivity)]
            exact_mod_cast h'
          calc
            ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) *
                (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
                  Complex.exp ((2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d))
              = (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ)) *
                (Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) *
                  Complex.exp ((2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) := by ring
            _ = (((d : ℝ) + 1)⁻¹ : ℂ) * 1 := by rw [hr, hexp]
            _ = (((d : ℝ) + 1)⁻¹ : ℂ) := mul_one _
        simp_rw [hterm]
        simp
      rw [h1, h2]
      have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
      have hcast : (((d : ℝ) + 1)⁻¹ : ℂ) = ((d : ℂ) + 1)⁻¹ := by push_cast; rfl
      rw [hcast]
      field_simp [hd1]
      ring
    simp only [rhoD, Matrix.trace_smul, Matrix.trace_sum, htr_phi, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    exact one_div_mul_cancel hd_ne

private lemma rhoD_inl_inl_eq_zero {d : ℕ} {i i' : Fin d} (hne : i ≠ i') :
    rhoD d (Sum.inl i) (Sum.inl i') = 0 := by
  simp only [rhoD, Matrix.smul_apply, Matrix.sum_apply, proj, Matrix.of_apply, phiK, smul_eq_mul]
  have hsum : ∑ k : Fin d,
      (if i = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0) *
      star (if i' = k then ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i = k
    · have h2 : i' ≠ k := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]
  rw [hsum, mul_zero]

private lemma rhoD_inr_inr_eq_zero {d : ℕ} (hd : 1 ≤ d) {j j' : Fin d} (hne : j ≠ j') :
    rhoD d (Sum.inr j) (Sum.inr j') = 0 := by
  simp only [rhoD, Matrix.smul_apply, Matrix.sum_apply, proj, Matrix.of_apply, phiK, smul_eq_mul]
  let c : ℂ := ((1 / Real.sqrt (d + 1) : ℝ) : ℂ)
  have hterm : ∀ k : Fin d,
      (c * Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) *
      star (c * Complex.exp (-(2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d)) =
      (c * star c) *
        Complex.exp (2 * Real.pi * Complex.I * (((j' : ℤ) - (j : ℤ) : ℤ) : ℂ) *
          ((k : ℕ) : ℂ) / (d : ℂ)) := by
    intro k
    rw [Complex.star_def, map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-(2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d) =
        (2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
    rw [hconj]
    have hexp :
        Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) *
        Complex.exp ((2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d) =
        Complex.exp (2 * Real.pi * Complex.I * (((j' : ℤ) - (j : ℤ) : ℤ) : ℂ) *
          ((k : ℕ) : ℂ) / (d : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      c * Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) *
          ((starRingEnd ℂ) c *
            Complex.exp ((2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d))
        = (c * (starRingEnd ℂ) c) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d) *
            Complex.exp ((2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d)) := by ring
      _ = _ := by rw [hexp]
  simp_rw [show ∀ k : Fin d,
      (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / d)) *
      star (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((j' : ℕ) * (k : ℕ) : ℂ)) / d)) =
      (c * star c) *
        Complex.exp (2 * Real.pi * Complex.I * (((j' : ℤ) - (j : ℤ) : ℤ) : ℂ) *
          ((k : ℕ) : ℂ) / (d : ℂ)) from hterm]
  rw [← Finset.mul_sum, sum_exp_int_mul hd ((j' : ℤ) - (j : ℤ))]
  have hndvd : ¬ ((d : ℤ) ∣ ((j' : ℤ) - (j : ℤ))) := by
    rintro ⟨q, hq⟩
    have hj : (j : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr j.2
    have hj' : (j' : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr j'.2
    have hne_z : (j' : ℤ) - (j : ℤ) ≠ 0 := by
      intro h0
      apply hne
      ext
      omega
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hne_z hq
    have hq_ge1 : 1 ≤ |q| := Int.one_le_abs hq_ne
    have habs : |(j' : ℤ) - (j : ℤ)| < (d : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hge : (d : ℤ) ≤ |(j' : ℤ) - (j : ℤ)| := by
      rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      nlinarith
    omega
  simp [hndvd]

private lemma two_dephase_rhoD_sub_rhoD_posSemidef (d : ℕ) (hd : 1 ≤ d) :
    ((2 : ℂ) • dephase (rhoD d) - rhoD d).PosSemidef := by
  let sgn : Fin d ⊕ Fin d → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
  let Z : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := Matrix.diagonal sgn
  have hEq : (2 : ℂ) • dephase (rhoD d) - rhoD d = Z * rhoD d * Zᴴ := by
    ext x y
    have hZ : (Z * rhoD d * Zᴴ) x y = sgn x * rhoD d x y * star (sgn y) := by
      simp [Z, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
    rw [hZ]
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        by_cases h : i = i'
        · subst h
          simp [dephase, sgn]; ring
        · simp [dephase, sgn, h, rhoD_inl_inl_eq_zero h]
      | inr j =>
        simp [dephase, sgn]
    | inr j =>
      cases y with
      | inl i =>
        simp [dephase, sgn]
      | inr j' =>
        by_cases h : j = j'
        · subst h
          simp [dephase, sgn]; ring
        · simp [dephase, sgn, h, rhoD_inr_inr_eq_zero hd h]
  rw [hEq]
  exact (isDensityMatrix_rhoD d hd).1.mul_mul_conjTranspose_same Z

private lemma exists_DIO_maxCoh2_to_rhoD (d : ℕ) (hd : 1 ≤ d) :
    ∃ Λ : QAlgorithms.Superop (Fin 2) (Fin d ⊕ Fin d), IsDIO Λ ∧ Λ (maxCoh 2) = rhoD d := by
  let e : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
  let P : Matrix (Fin (d + d)) (Fin d ⊕ Fin d) ℂ :=
    Matrix.of fun a b => if e b = a then 1 else 0
  have hPhP : Pᴴ * P = 1 := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      Matrix.one_apply]
    have hterm : ∀ a : Fin (d + d),
        star (if e b₁ = a then (1 : ℂ) else 0) * (if e b₂ = a then (1 : ℂ) else 0) =
        if a = e b₁ then (if e b₂ = e b₁ then 1 else 0) else 0 := by
      intro a
      by_cases h1 : e b₁ = a
      · subst h1; simp
      · have h1' : a ≠ e b₁ := Ne.symm h1
        simp [h1, h1']
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : b₁ = b₂
    · subst h; simp
    · have he : e b₂ ≠ e b₁ := fun h' => h (e.injective h'.symm)
      simp [h, he]
  have hPPh : P * Pᴴ = 1 := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      Matrix.one_apply]
    have hterm : ∀ b : Fin d ⊕ Fin d,
        (if e b = a₁ then (1 : ℂ) else 0) * star (if e b = a₂ then (1 : ℂ) else 0) =
        if b = e.symm a₁ then (if a₁ = a₂ then 1 else 0) else 0 := by
      intro b
      by_cases h1 : e b = a₁
      · have hb : b = e.symm a₁ := by rw [← h1, Equiv.symm_apply_apply]
        subst hb
        simp [h1]
      · have hb : b ≠ e.symm a₁ := fun hb => h1 (by rw [hb, Equiv.apply_symm_apply])
        simp [h1, hb]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hP_dephase : ∀ M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ,
      dephase (P * M * Pᴴ) = P * dephase M * Pᴴ := by
    intro M
    ext a₁ a₂
    have hentry : ∀ A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ,
        (P * A * Pᴴ) a₁ a₂ = A (e.symm a₁) (e.symm a₂) := by
      intro A
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
      have hinner : ∀ b : Fin d ⊕ Fin d,
          (∑ b' : Fin d ⊕ Fin d, (if e b' = a₁ then (1 : ℂ) else 0) * A b' b) =
          A (e.symm a₁) b := by
        intro b
        have h1 : ∀ b' : Fin d ⊕ Fin d,
            (if e b' = a₁ then (1 : ℂ) else 0) * A b' b =
            if b' = e.symm a₁ then A b' b else 0 := by
          intro b'
          by_cases h : e b' = a₁
          · have hb : b' = e.symm a₁ := by rw [← h, Equiv.symm_apply_apply]
            simp [hb]
          · have hb : b' ≠ e.symm a₁ := fun hb => h (by rw [hb, Equiv.apply_symm_apply])
            simp [h, hb]
        simp_rw [h1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      have h2 : ∀ b : Fin d ⊕ Fin d,
          A (e.symm a₁) b * star (if e b = a₂ then (1 : ℂ) else 0) =
          if b = e.symm a₂ then A (e.symm a₁) b else 0 := by
        intro b
        by_cases h : e b = a₂
        · have hb : b = e.symm a₂ := by rw [← h, Equiv.symm_apply_apply]
          simp [hb]
        · have hb : b ≠ e.symm a₂ := fun hb => h (by rw [hb, Equiv.apply_symm_apply])
          simp [h, hb]
      simp_rw [h2]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hentry (dephase M)]
    by_cases h : a₁ = a₂
    · subst h; simp [dephase, hentry M]
    · have hne : e.symm a₁ ≠ e.symm a₂ := fun h' => h (e.symm.injective h')
      simp [dephase, h, hne]
  let ρ' : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := P * rhoD d * Pᴴ
  have hρ'_dm : QAlgorithms.IsDensityMatrix ρ' := by
    refine ⟨(isDensityMatrix_rhoD d hd).1.mul_mul_conjTranspose_same P, ?_⟩
    simp only [ρ']
    rw [Matrix.trace_mul_cycle P (rhoD d) Pᴴ, hPhP, Matrix.one_mul,
      (isDensityMatrix_rhoD d hd).2]
  have hρ'_psd : ((2 : ℂ) • dephase ρ' - ρ').PosSemidef := by
    have hEq : (2 : ℂ) • dephase ρ' - ρ' = P * ((2 : ℂ) • dephase (rhoD d) - rhoD d) * Pᴴ := by
      simp only [ρ', hP_dephase, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hEq]
    exact (two_dephase_rhoD_sub_rhoD_posSemidef d hd).mul_mul_conjTranspose_same P
  obtain ⟨Λ', hΛ'_DIO, hΛ'_map⟩ :=
    (SchmidtNonAdd.proposition_1 2 (d + d) ρ' hρ'_dm).mpr hρ'_psd
  let Λ : QAlgorithms.Superop (Fin 2) (Fin d ⊕ Fin d) := fun X => Pᴴ * Λ' X * P
  refine ⟨Λ, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, E, hEk, hEa⟩ := hΛ'_DIO.1
    refine ⟨m, fun j => Pᴴ * E j, ?_, ?_⟩
    · unfold QAlgorithms.IsKrausFamily at hEk ⊢
      have hterm : ∀ j : Fin m, (Pᴴ * E j)ᴴ * (Pᴴ * E j) = (E j)ᴴ * E j := by
        intro j
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc P Pᴴ, hPPh, Matrix.one_mul]
      simp_rw [hterm]
      exact hEk
    · intro X
      simp only [Λ, hEa, QAlgorithms.krausApply, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp [Matrix.mul_assoc]
  · intro X
    simp only [Λ, hΛ'_DIO.2 X]
    have hPh_dephase : ∀ Y : Matrix (Fin (d + d)) (Fin (d + d)) ℂ,
        Pᴴ * dephase Y * P = dephase (Pᴴ * Y * P) := by
      intro Y
      have h := hP_dephase (Pᴴ * Y * P)
      have h1 : P * (Pᴴ * Y * P) * Pᴴ = Y := by
        calc
          P * (Pᴴ * Y * P) * Pᴴ = (P * Pᴴ) * Y * (P * Pᴴ) := by simp [Matrix.mul_assoc]
          _ = Y := by rw [hPPh, Matrix.one_mul, Matrix.mul_one]
      rw [h1] at h
      calc
        Pᴴ * dephase Y * P = Pᴴ * (P * dephase (Pᴴ * Y * P) * Pᴴ) * P := by rw [h]
        _ = (Pᴴ * P) * dephase (Pᴴ * Y * P) * (Pᴴ * P) := by simp [Matrix.mul_assoc]
        _ = dephase (Pᴴ * Y * P) := by rw [hPhP, Matrix.one_mul, Matrix.mul_one]
    exact hPh_dephase (Λ' X)
  · simp only [Λ, hΛ'_map, ρ']
    calc
      Pᴴ * (P * rhoD d * Pᴴ) * P = (Pᴴ * P) * rhoD d * (Pᴴ * P) := by simp [Matrix.mul_assoc]
      _ = rhoD d := by rw [hPhP, Matrix.one_mul, Matrix.mul_one]

private lemma coherenceNumber_rhoD_le_succ (d : ℕ) :
    coherenceNumber (rhoD d) ≤ d + 1 := by
  unfold coherenceNumber
  apply Nat.sInf_le
  let c : ℂ := ((1 / Real.sqrt d : ℝ) : ℂ)
  refine ⟨d, fun k => c • phiK d k, ?_, ?_⟩
  · intro k
    unfold coherenceRankVec
    have hsupp : Function.support (c • phiK d k) ⊆
        ↑(({Sum.inl k} : Finset (Fin d ⊕ Fin d)) ∪ Finset.univ.image Sum.inr) := by
      intro x hx
      rw [Function.mem_support] at hx
      cases x with
      | inl i =>
        have hi : i = k := by
          by_contra hne
          simp [phiK, hne] at hx
        subst hi
        simp
      | inr j =>
        simp
    have hle := Set.ncard_le_ncard hsupp (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle
    have hcard : (({Sum.inl k} : Finset (Fin d ⊕ Fin d)) ∪ Finset.univ.image Sum.inr).card ≤ d + 1 := by
      calc
        (({Sum.inl k} : Finset (Fin d ⊕ Fin d)) ∪ Finset.univ.image Sum.inr).card
            ≤ ({Sum.inl k} : Finset (Fin d ⊕ Fin d)).card + (Finset.univ.image Sum.inr).card :=
              Finset.card_union_le _ _
        _ ≤ 1 + (Finset.univ : Finset (Fin d)).card := by
              gcongr
              · simp
              · exact Finset.card_image_le
        _ = d + 1 := by simp [add_comm]
    exact le_trans hle hcard
  · unfold rhoD
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext x y
    simp only [Matrix.smul_apply, proj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      c, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hc : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = ((1 / d : ℝ) : ℂ) := by
      have hr : (1 / Real.sqrt d) * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
        rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      exact_mod_cast hr
    calc
      ((1 / d : ℝ) : ℂ) * (phiK d k x * (starRingEnd ℂ) (phiK d k y))
          = (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
              (phiK d k x * (starRingEnd ℂ) (phiK d k y)) := by rw [hc]
      _ = ((1 / Real.sqrt d : ℝ) : ℂ) * phiK d k x *
            (((1 / Real.sqrt d : ℝ) : ℂ) * (starRingEnd ℂ) (phiK d k y)) := by ring

private lemma coherenceNumber_rhoD_ge_of_prime (d : ℕ) (hd : 1 ≤ d) (hp : d = 1 ∨ d.Prime) :
    d + 1 ≤ coherenceNumber (rhoD d) := by
  have hmem : coherenceNumber (rhoD d) ∈
      {k : ℕ | ∃ (m : ℕ) (v : Fin m → Fin d ⊕ Fin d → ℂ),
        (∀ a, coherenceRankVec (v a) ≤ k) ∧ rhoD d = ∑ a, proj (v a)} := by
    apply Nat.sInf_mem
    refine ⟨d + 1, ?_⟩
    -- Use the witness from coherenceNumber_rhoD_le_succ
    let c : ℂ := ((1 / Real.sqrt d : ℝ) : ℂ)
    refine ⟨d, fun k => c • phiK d k, ?_, ?_⟩
    · intro k
      unfold coherenceRankVec
      have hsupp : Function.support (c • phiK d k) ⊆
          ↑(({Sum.inl k} : Finset (Fin d ⊕ Fin d)) ∪ Finset.univ.image Sum.inr) := by
        intro x hx
        rw [Function.mem_support] at hx
        cases x with
        | inl i =>
          have hi : i = k := by
            by_contra hne
            simp [phiK, hne] at hx
          subst hi; simp
        | inr j => simp
      have hle := Set.ncard_le_ncard hsupp (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hle
      have hcard : (({Sum.inl k} : Finset (Fin d ⊕ Fin d)) ∪ Finset.univ.image Sum.inr).card ≤ d + 1 := by
        calc
          (({Sum.inl k} : Finset (Fin d ⊕ Fin d)) ∪ Finset.univ.image Sum.inr).card
              ≤ ({Sum.inl k} : Finset (Fin d ⊕ Fin d)).card + (Finset.univ.image Sum.inr).card :=
                Finset.card_union_le _ _
          _ ≤ 1 + (Finset.univ : Finset (Fin d)).card := by
                gcongr
                · simp
                · exact Finset.card_image_le
          _ = d + 1 := by simp [add_comm]
      exact le_trans hle hcard
    · unfold rhoD
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext x y
      simp only [Matrix.smul_apply, proj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        c, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hc : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = ((1 / d : ℝ) : ℂ) := by
        have hr : (1 / Real.sqrt d) * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
          rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
        exact_mod_cast hr
      calc
        ((1 / d : ℝ) : ℂ) * (phiK d k x * (starRingEnd ℂ) (phiK d k y))
            = (((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
                (phiK d k x * (starRingEnd ℂ) (phiK d k y)) := by rw [hc]
        _ = ((1 / Real.sqrt d : ℝ) : ℂ) * phiK d k x *
              (((1 / Real.sqrt d : ℝ) : ℂ) * (starRingEnd ℂ) (phiK d k y)) := by ring
  obtain ⟨m, v, hv_rank, hv_sum⟩ := hmem
  have hex_nz : ∃ a : Fin m, v a ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : rhoD d = 0 := by
      rw [hv_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      ext x y; simp [proj, h a]
    have htr := (isDensityMatrix_rhoD d hd).2
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨a₀, ha₀_ne⟩ := hex_nz
  -- Define explicit orthogonal complement vectors psi j
  let psi : Fin d → Fin d ⊕ Fin d → ℂ := fun j x =>
    match x with
    | Sum.inl i => -Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) * (i : ℕ) : ℂ) / (d : ℂ))
    | Sum.inr j' => if j' = j then 1 else 0
  have horth_phi : ∀ j k : Fin d, ∑ x : Fin d ⊕ Fin d, star (psi j x) * phiK d k x = 0 := by
    intro j k
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin d, star (psi j (Sum.inl i)) * phiK d k (Sum.inl i) =
        -((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ)) := by
      simp only [psi, phiK, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        star_neg, Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ) / (d : ℂ)) =
          -(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ) := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
      rw [hconj]
      ring
    have h2 : ∑ j' : Fin d, star (psi j (Sum.inr j')) * phiK d k (Sum.inr j') =
        ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ)) := by
      have hterm : ∀ j' : Fin d,
          star (psi j (Sum.inr j')) * phiK d k (Sum.inr j') =
          if j' = j then phiK d k (Sum.inr j') else 0 := by
        intro j'
        by_cases h : j' = j <;> simp [psi, h]
      simp_rw [hterm]
      simp [phiK]
    rw [h1, h2]
    ring
  have horth_v : ∀ j : Fin d, ∑ x : Fin d ⊕ Fin d, star (psi j x) * v a₀ x = 0 := by
    intro j
    have hq_proj : ∀ u : Fin d ⊕ Fin d → ℂ,
        star (psi j) ⬝ᵥ proj u *ᵥ (psi j) =
        ((‖∑ x, star (psi j x) * u x‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      let z : ℂ := ∑ x, star (psi j x) * u x
      have hmul : star (psi j) ⬝ᵥ proj u *ᵥ (psi j) = z * star z := by
        simp only [z, dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hmul, Complex.star_def, Complex.mul_conj']
      norm_cast
    have hlhs : star (psi j) ⬝ᵥ rhoD d *ᵥ (psi j) = 0 := by
      simp only [rhoD, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum, hq_proj, horth_phi, norm_zero, sq, mul_zero,
        Complex.ofReal_zero, Finset.sum_const_zero]
    have hrhs : star (psi j) ⬝ᵥ (∑ a : Fin m, proj (v a)) *ᵥ (psi j) =
        ((∑ a : Fin m, ‖∑ x, star (psi j x) * v a x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, hq_proj, Complex.ofReal_sum]
    have hsum0 : (∑ a : Fin m, ‖∑ x, star (psi j x) * v a x‖ ^ 2 : ℝ) = 0 := by
      have h : ((∑ a : Fin m, ‖∑ x, star (psi j x) * v a x‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← hrhs, ← hv_sum, hlhs]
      exact_mod_cast h
    have ha0_sq : ‖∑ x, star (psi j x) * v a₀ x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hsum0 a₀ (Finset.mem_univ a₀)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0_sq)
  -- Express v a₀ as ∑ k, c k • phiK d k
  let c : Fin d → ℂ := fun k => ((Real.sqrt (d + 1) : ℝ) : ℂ) * v a₀ (Sum.inl k)
  have hv_eq : v a₀ = ∑ k : Fin d, c k • phiK d k := by
    have hsqrt_ne : ((Real.sqrt (d + 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (d : ℝ) + 1)).ne'
    have hsqrt_mul : ((Real.sqrt (d + 1) : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) = 1 := by
      have hr : Real.sqrt (d + 1) * (1 / Real.sqrt (d + 1)) = 1 :=
        mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (d : ℝ) + 1)).ne'
      exact_mod_cast hr
    ext x
    cases x with
    | inl i =>
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiK, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c]
      calc
        v a₀ (Sum.inl i) = 1 * v a₀ (Sum.inl i) := (one_mul _).symm
        _ = (((Real.sqrt (d + 1) : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ)) *
            v a₀ (Sum.inl i) := by rw [hsqrt_mul]
        _ = ((Real.sqrt (d + 1) : ℝ) : ℂ) * v a₀ (Sum.inl i) *
            ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) := by ring
    | inr j =>
      have hrel := horth_v j
      rw [Fintype.sum_sum_type] at hrel
      have hpart1 : ∑ i : Fin d, star (psi j (Sum.inl i)) * v a₀ (Sum.inl i) =
          -∑ i : Fin d, v a₀ (Sum.inl i) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (i : ℕ) : ℂ)) / (d : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [psi, star_neg, Complex.star_def, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((j : ℕ) * (i : ℕ) : ℂ) / (d : ℂ)) =
            -(2 * Real.pi * Complex.I * ((j : ℕ) * (i : ℕ) : ℂ)) / (d : ℂ) := by
          simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
        rw [hconj]
        ring
      have hpart2 : ∑ j' : Fin d, star (psi j (Sum.inr j')) * v a₀ (Sum.inr j') =
          v a₀ (Sum.inr j) := by
        have hterm : ∀ j' : Fin d,
            star (psi j (Sum.inr j')) * v a₀ (Sum.inr j') =
            if j' = j then v a₀ (Sum.inr j') else 0 := by
          intro j'
          by_cases h : j' = j <;> simp [psi, h]
        simp_rw [hterm]
        simp
      rw [hpart1, hpart2] at hrel
      have hinr : v a₀ (Sum.inr j) = ∑ k : Fin d, v a₀ (Sum.inl k) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ)) :=
        (neg_add_eq_zero.mp hrel).symm
      rw [hinr]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiK, c]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        v a₀ (Sum.inl k) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ))
          = (((Real.sqrt (d + 1) : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ)) *
              (v a₀ (Sum.inl k) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ))) := by
            rw [hsqrt_mul, one_mul]
        _ = ((Real.sqrt (d + 1) : ℝ) : ℂ) * v a₀ (Sum.inl k) *
              (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ))) := by
            ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply ha₀_ne
    rw [hv_eq]
    simp [hc0]
  have hlem := (SchmidtNonAdd.lemma_1 d hd).1 hp c hc_ne
  rw [← hv_eq] at hlem
  exact le_trans hlem (hv_rank a₀)

private lemma coherenceNumber_rhoD_le_composite (d : ℕ) (hd : 1 ≤ d) (hnot : ¬ (d = 1 ∨ d.Prime)) :
    coherenceNumber (rhoD d) ≤ d := by
  have hd2 : 2 ≤ d := by
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · exact (hnot (Or.inl rfl)).elim
    · exact hlt
  have hnot_prime : ¬ d.Prime := fun hp => hnot (Or.inr hp)
  let r := d.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_ge2 : 2 ≤ r := hr_prime.two_le
  have hr_dvd : r ∣ d := Nat.minFac_dvd d
  have hr_lt : r < d := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hr_dvd) with h | h
    · exact h
    · exact (hnot_prime (h ▸ hr_prime)).elim
  let s := d / r
  have hrs : r * s = d := Nat.mul_div_cancel' hr_dvd
  have hs_ge2 : 2 ≤ s := by
    by_contra hs_lt
    have hs_le1 : s ≤ 1 := by omega
    have : d ≤ r := by nlinarith
    omega
  have hr_pos : 0 < r := by omega
  have hs_pos : 0 < s := by omega
  let u : Fin r × Fin s → Fin d → ℂ := fun p k =>
    if (k : ℕ) % r = (p.1 : ℕ) then
      ((1 / Real.sqrt s : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℕ) : ℂ) * (((k : ℕ) / r : ℕ) : ℂ) / (s : ℂ))
    else 0
  let w : Fin r × Fin s → Fin d ⊕ Fin d → ℂ := fun p =>
    ((1 / Real.sqrt d : ℝ) : ℂ) • ∑ k : Fin d, u p k • phiK d k
  -- Step 1: completeness ∑ p, u p k * star (u p k') = δ_{k, k'}
  have hu_complete : ∀ k k' : Fin d,
      ∑ p : Fin r × Fin s, u p k * star (u p k') = if k = k' then 1 else 0 := by
    intro k k'
    rw [Fintype.sum_prod_type]
    by_cases hmod : (k : ℕ) % r = (k' : ℕ) % r
    · let a₀ : Fin r := ⟨(k : ℕ) % r, Nat.mod_lt _ hr_pos⟩
      have houter : ∀ a : Fin r,
          (∑ b : Fin s, u (a, b) k * star (u (a, b) k')) =
          if a = a₀ then (∑ b : Fin s, u (a₀, b) k * star (u (a₀, b) k')) else 0 := by
        intro a
        by_cases ha : a = a₀
        · subst ha; simp
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : (k : ℕ) % r ≠ (a : ℕ) := by
            intro heq; apply ha; ext; exact heq.symm
          simp [u, hne]
      rw [Finset.sum_congr rfl fun a _ => houter a]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let d1 : ℕ := (k : ℕ) / r
      let d2 : ℕ := (k' : ℕ) / r
      have hterm : ∀ b : Fin s, u (a₀, b) k * star (u (a₀, b) k') =
          ((1 / (s : ℝ) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((d1 : ℤ) - (d2 : ℤ) : ℤ) : ℂ) * ((b : ℕ) : ℂ) / (s : ℂ)) := by
        intro b
        have hk1 : (k : ℕ) % r = (a₀ : ℕ) := rfl
        have hk2 : (k' : ℕ) % r = (a₀ : ℕ) := hmod.symm
        simp only [u, hk1, hk2, ↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) *
            ((d2 : ℕ) : ℂ) / (s : ℂ)) =
            -(2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) *
            ((d2 : ℕ) : ℂ) / (s : ℂ)) := by
          simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
          ring
        rw [show (k' : ℕ) / r = d2 from rfl, show (k : ℕ) / r = d1 from rfl, hconj]
        have hc : ((1 / Real.sqrt s : ℝ) : ℂ) * ((1 / Real.sqrt s : ℝ) : ℂ) =
            ((1 / (s : ℝ) : ℝ) : ℂ) := by
          have hr' : (1 / Real.sqrt s) * (1 / Real.sqrt s) = 1 / (s : ℝ) := by
            rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s)]
          exact_mod_cast hr'
        have hexp :
            Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) * ((d1 : ℕ) : ℂ) / (s : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) *
              ((d2 : ℕ) : ℂ) / (s : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I *
              (((d1 : ℤ) - (d2 : ℤ) : ℤ) : ℂ) * ((b : ℕ) : ℂ) / (s : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          ((1 / Real.sqrt s : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) * ((d1 : ℕ) : ℂ) / (s : ℂ)) *
              (((1 / Real.sqrt s : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) *
                  ((d2 : ℕ) : ℂ) / (s : ℂ))))
            = (((1 / Real.sqrt s : ℝ) : ℂ) * ((1 / Real.sqrt s : ℝ) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) * ((d1 : ℕ) : ℂ) / (s : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) *
                  ((d2 : ℕ) : ℂ) / (s : ℂ)))) := by ring
          _ = _ := by rw [hc, hexp]
      simp_rw [hterm, ← Finset.mul_sum, sum_exp_int_mul (by omega : 1 ≤ s)]
      have hdiv_lt : d1 < s := by
        dsimp only [d1]
        rw [Nat.div_lt_iff_lt_mul hr_pos]
        calc (k : ℕ) < d := k.2
          _ = s * r := by rw [← hrs, mul_comm]
      have hdiv_lt' : d2 < s := by
        dsimp only [d2]
        rw [Nat.div_lt_iff_lt_mul hr_pos]
        calc (k' : ℕ) < d := k'.2
          _ = s * r := by rw [← hrs, mul_comm]
      by_cases hk_eq : k = k'
      · subst hk_eq
        simp only [d1, d2, sub_self, dvd_zero, ↓reduceIte]
        have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        exact one_div_mul_cancel hs_ne
      · have hdiv_ne : d1 ≠ d2 := by
          intro heq
          apply hk_eq
          ext
          rw [← Nat.div_add_mod (k : ℕ) r, ← Nat.div_add_mod (k' : ℕ) r]
          have h12 : (k : ℕ) / r = (k' : ℕ) / r := heq
          rw [h12, hmod]
        have hndvd : ¬ ((s : ℤ) ∣ ((d1 : ℤ) - (d2 : ℤ))) := by
          rintro ⟨q, hq⟩
          have hne_z : (d1 : ℤ) - (d2 : ℤ) ≠ 0 := by omega
          have hq_ne : q ≠ 0 := by
            intro hq0; rw [hq0, mul_zero] at hq; exact hne_z hq
          have hq_ge1 : 1 ≤ |q| := Int.one_le_abs hq_ne
          have habs : |(d1 : ℤ) - (d2 : ℤ)| < (s : ℤ) := by
            have hd1_nn : (0 : ℤ) ≤ (d1 : ℤ) := Int.natCast_nonneg d1
            have hd2_nn : (0 : ℤ) ≤ (d2 : ℤ) := Int.natCast_nonneg d2
            have hd1_lt : (d1 : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr hdiv_lt
            have hd2_lt : (d2 : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr hdiv_lt'
            rw [abs_lt]; constructor <;> linarith
          have hge : (s : ℤ) ≤ |(d1 : ℤ) - (d2 : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
            nlinarith
          omega
        simp [hk_eq, hndvd]
    · have hk_ne : k ≠ k' := fun h => hmod (by rw [h])
      simp only [hk_ne, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : (k : ℕ) % r = (a : ℕ)
      · have h2 : (k' : ℕ) % r ≠ (a : ℕ) := fun h => hmod (h1.trans h.symm)
        simp [u, h1, h2]
      · simp [u, h1]
  -- Step 2: rhoD d = ∑ p, proj (w p)
  have hsum_proj : rhoD d = ∑ p : Fin r × Fin s, proj (w p) := by
    ext x y
    have hc : ((1 / Real.sqrt d : ℝ) : ℂ) * star ((1 / Real.sqrt d : ℝ) : ℂ) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      have hr' : (1 / Real.sqrt d) * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
        rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      exact_mod_cast hr'
    have hfactor : ∀ p : Fin r × Fin s,
        proj (w p) x y =
        ((1 / (d : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin d, ∑ k' : Fin d, (u p k * star (u p k')) * (phiK d k x * star (phiK d k' y)) := by
      intro p
      simp only [proj, Matrix.of_apply, w, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        star_mul', star_sum]
      have hexpand : (∑ k : Fin d, u p k * phiK d k x) *
          (∑ k' : Fin d, star (u p k') * star (phiK d k' y)) =
          ∑ k : Fin d, ∑ k' : Fin d, (u p k * star (u p k')) * (phiK d k x * star (phiK d k' y)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        ring
      calc
        ((1 / Real.sqrt d : ℝ) : ℂ) * (∑ k : Fin d, u p k * phiK d k x) *
            (star ((1 / Real.sqrt d : ℝ) : ℂ) * (∑ k' : Fin d, star (u p k') * star (phiK d k' y)))
          = (((1 / Real.sqrt d : ℝ) : ℂ) * star ((1 / Real.sqrt d : ℝ) : ℂ)) *
            ((∑ k : Fin d, u p k * phiK d k x) *
              (∑ k' : Fin d, star (u p k') * star (phiK d k' y))) := by ring
        _ = _ := by rw [hc, hexpand]
    simp only [rhoD, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun p _ => hfactor p, ← Finset.mul_sum]
    congr 1
    simp only [proj, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k' : Fin d,
        ∑ p : Fin r × Fin s, (u p k * star (u p k')) * (phiK d k x * star (phiK d k' y)) =
        if k = k' then phiK d k x * star (phiK d k y) else 0 := by
      intro k'
      rw [← Finset.sum_mul, hu_complete k k']
      by_cases h : k = k'
      · subst h; simp
      · simp [h]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Step 3: coherenceRankVec (w p) ≤ d for every p = (a, b)
  have hrank_w : ∀ p : Fin r × Fin s, coherenceRankVec (w p) ≤ d := by
    intro ⟨a, b⟩
    unfold coherenceRankVec
    have hsupp_eq : Function.support (w (a, b)) =
        ↑(Finset.univ.filter fun x : Fin d ⊕ Fin d => w (a, b) x ≠ 0) := by
      ext x; simp [Function.mem_support]
    rw [hsupp_eq, Set.ncard_coe_finset]
    have hsplit : (Finset.univ.filter fun x : Fin d ⊕ Fin d => w (a, b) x ≠ 0).card =
        (Finset.univ.filter fun i : Fin d => w (a, b) (Sum.inl i) ≠ 0).card +
        (Finset.univ.filter fun j : Fin d => w (a, b) (Sum.inr j) ≠ 0).card := by
      rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
    rw [hsplit]
    -- Bound inl support ≤ s
    have hinl_sub : (Finset.univ.filter fun i : Fin d => w (a, b) (Sum.inl i) ≠ 0) ⊆
        Finset.univ.filter fun i : Fin d => (i : ℕ) % r = (a : ℕ) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hne
      apply hi.2
      simp only [w, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, phiK, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, u, hne, zero_mul, mul_zero]
    have hinl_card : (Finset.univ.filter fun i : Fin d => w (a, b) (Sum.inl i) ≠ 0).card ≤ s := by
      let f : Fin d → Fin s := fun i => ⟨(i : ℕ) / r, by
        rw [Nat.div_lt_iff_lt_mul hr_pos]
        calc (i : ℕ) < d := i.2
          _ = s * r := by rw [← hrs, mul_comm]⟩
      have hinj : Set.InjOn f ↑(Finset.univ.filter fun i : Fin d => (i : ℕ) % r = (a : ℕ)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 : (i₁ : ℕ) % r = (a : ℕ) := (Finset.mem_filter.mp hi₁).2
        have h2 : (i₂ : ℕ) % r = (a : ℕ) := (Finset.mem_filter.mp hi₂).2
        have hdiv : (i₁ : ℕ) / r = (i₂ : ℕ) / r := congrArg Fin.val heq
        ext
        rw [← Nat.div_add_mod (i₁ : ℕ) r, ← Nat.div_add_mod (i₂ : ℕ) r, hdiv, h1, h2]
      calc (Finset.univ.filter fun i : Fin d => w (a, b) (Sum.inl i) ≠ 0).card
          ≤ (Finset.univ.filter fun i : Fin d => (i : ℕ) % r = (a : ℕ)).card :=
            Finset.card_le_card hinl_sub
        _ ≤ (Finset.univ : Finset (Fin s)).card :=
            Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        _ = s := by simp
    -- Bound inr support ≤ r
    have hinr_zero : ∀ j : Fin d, (j : ℕ) % s ≠ (b : ℕ) → w (a, b) (Sum.inr j) = 0 := by
      intro j hj_ne
      simp only [w, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, phiK]
      let g : Fin s → Fin d := fun t => ⟨(a : ℕ) + (t : ℕ) * r, by
        have ht1 : (t : ℕ) + 1 ≤ s := t.2
        calc (a : ℕ) + (t : ℕ) * r < r + (t : ℕ) * r := Nat.add_lt_add_right a.2 _
          _ = ((t : ℕ) + 1) * r := by ring
          _ ≤ s * r := Nat.mul_le_mul_right r ht1
          _ = d := by rw [mul_comm, hrs]⟩
      have hsum_coset : ∑ k : Fin d, u (a, b) k *
            (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ))) =
          ∑ t : Fin s, u (a, b) (g t) *
            (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * ((g t : ℕ)) : ℂ)) / (d : ℂ))) := by
        have hfilter : ∑ k : Fin d, u (a, b) k *
              (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ))) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) % r = (a : ℕ)),
              u (a, b) k * (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (k : ℕ) : ℂ)) / (d : ℂ))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : (k : ℕ) % r = (a : ℕ) <;> simp [u, hk]
        rw [hfilter]
        symm
        refine Finset.sum_nbij g ?_ ?_ ?_ ?_
        · intro t _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [g, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
        · intro t₁ _ t₂ _ heq
          have hval : (a : ℕ) + (t₁ : ℕ) * r = (a : ℕ) + (t₂ : ℕ) * r := congrArg Fin.val heq
          have hmul : (t₁ : ℕ) * r = (t₂ : ℕ) * r := Nat.add_left_cancel hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr_pos hmul)
        · intro k hk
          have hmod : (k : ℕ) % r = (a : ℕ) := (Finset.mem_filter.mp hk).2
          have hlt : (k : ℕ) / r < s := by
            rw [Nat.div_lt_iff_lt_mul hr_pos]
            calc (k : ℕ) < d := k.2
              _ = s * r := by rw [← hrs, mul_comm]
          refine ⟨⟨(k : ℕ) / r, hlt⟩, Finset.mem_univ _, ?_⟩
          ext
          simp only [g]
          have hdm := Nat.div_add_mod (k : ℕ) r
          linarith [mul_comm r ((k : ℕ) / r)]
        · intro _ _; rfl
      rw [hsum_coset]
      have hterm : ∀ t : Fin s,
          u (a, b) (g t) * (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (g t : ℕ) : ℂ)) / (d : ℂ))) =
          (((1 / Real.sqrt s : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (a : ℕ) : ℂ)) / (d : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (j : ℤ) : ℤ) : ℂ) *
            ((t : ℕ) : ℂ) / (s : ℂ)) := by
        intro t
        have hmod : (g t : ℕ) % r = (a : ℕ) := by
          simp only [g, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
        have hdiv : (g t : ℕ) / r = (t : ℕ) := by
          simp only [g, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt a.2, zero_add]
        simp only [u, hmod, hdiv, ↓reduceIte]
        have hd_eq : (d : ℂ) = (r : ℂ) * (s : ℂ) := by exact_mod_cast hrs.symm
        have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
        have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
        have hexp :
            Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (s : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (g t : ℕ) : ℂ)) / (d : ℂ)) =
            Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (a : ℕ) : ℂ)) / (d : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((b : ℤ) - (j : ℤ) : ℤ) : ℂ) *
              ((t : ℕ) : ℂ) / (s : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have hgval : ((g t : ℕ) : ℂ) = (a : ℂ) + (t : ℂ) * (r : ℂ) := by
            simp [g]
          rw [hgval, hd_eq]
          push_cast
          field_simp [hr_ne, hs_ne]
          ring
        calc
          ((1 / Real.sqrt s : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (s : ℂ)) *
              (((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (g t : ℕ) : ℂ)) / (d : ℂ)))
            = ((1 / Real.sqrt s : ℝ) : ℂ) * ((1 / Real.sqrt (d + 1) : ℝ) : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (s : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℕ) * (g t : ℕ) : ℂ)) / (d : ℂ))) := by ring
          _ = _ := by rw [hexp]; ring
      simp_rw [hterm, ← Finset.mul_sum, sum_exp_int_mul (by omega : 1 ≤ s)]
      have hndvd : ¬ ((s : ℤ) ∣ ((b : ℤ) - (j : ℤ))) := by
        intro hdvd
        have hmod_eq : (b : ℤ) % (s : ℤ) = (j : ℤ) % (s : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        have hnat : (b : ℕ) % s = (j : ℕ) % s := by exact_mod_cast hmod_eq
        rw [Nat.mod_eq_of_lt b.2] at hnat
        exact hj_ne hnat.symm
      simp [hndvd]
    have hinr_sub : (Finset.univ.filter fun j : Fin d => w (a, b) (Sum.inr j) ≠ 0) ⊆
        Finset.univ.filter fun j : Fin d => (j : ℕ) % s = (b : ℕ) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hne
      exact hj.2 (hinr_zero j hne)
    have hinr_card : (Finset.univ.filter fun j : Fin d => w (a, b) (Sum.inr j) ≠ 0).card ≤ r := by
      let f : Fin d → Fin r := fun j => ⟨(j : ℕ) / s, by
        rw [Nat.div_lt_iff_lt_mul hs_pos]
        calc (j : ℕ) < d := j.2
          _ = r * s := hrs.symm⟩
      have hinj : Set.InjOn f ↑(Finset.univ.filter fun j : Fin d => (j : ℕ) % s = (b : ℕ)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : (j₁ : ℕ) % s = (b : ℕ) := (Finset.mem_filter.mp hj₁).2
        have h2 : (j₂ : ℕ) % s = (b : ℕ) := (Finset.mem_filter.mp hj₂).2
        have hdiv : (j₁ : ℕ) / s = (j₂ : ℕ) / s := congrArg Fin.val heq
        ext
        rw [← Nat.div_add_mod (j₁ : ℕ) s, ← Nat.div_add_mod (j₂ : ℕ) s, hdiv, h1, h2]
      calc (Finset.univ.filter fun j : Fin d => w (a, b) (Sum.inr j) ≠ 0).card
          ≤ (Finset.univ.filter fun j : Fin d => (j : ℕ) % s = (b : ℕ)).card :=
            Finset.card_le_card hinr_sub
        _ ≤ (Finset.univ : Finset (Fin r)).card :=
            Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        _ = r := by simp
    have hsr : s + r ≤ d := by nlinarith
    omega
  -- Step 4: conclude coherenceNumber (rhoD d) ≤ d
  unfold coherenceNumber
  apply Nat.sInf_le
  let e := (Fintype.equivFin (Fin r × Fin s)).symm
  refine ⟨Fintype.card (Fin r × Fin s), fun idx => w (e idx), fun idx => hrank_w (e idx), ?_⟩
  rw [hsum_proj]
  exact (Equiv.sum_comp e (fun p => proj (w p))).symm

theorem solution (d : ℕ) (hd : 1 ≤ d) :
    (∃ Λ : QAlgorithms.Superop (Fin 2) (Fin d ⊕ Fin d), IsDIO Λ ∧ Λ (maxCoh 2) = rhoD d) ∧
      (coherenceNumber (rhoD d) = d + 1 ↔ (d = 1 ∨ d.Prime)) ∧
      (¬ (d = 1 ∨ d.Prime) → coherenceNumber (rhoD d) ≤ d) := by
  refine ⟨exists_DIO_maxCoh2_to_rhoD d hd, ?_, coherenceNumber_rhoD_le_composite d hd⟩
  constructor
  · intro heq
    by_contra hnot
    have hle := coherenceNumber_rhoD_le_composite d hd hnot
    omega
  · intro hp
    exact le_antisymm (coherenceNumber_rhoD_le_succ d)
      (coherenceNumber_rhoD_ge_of_prime d hd hp)
