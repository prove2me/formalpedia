-- Prove2me | solution 1 for NAGFlow.GSSpectrum.rho_NAG
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:31.684768+00:00
-- url     : https://prove2.me/submissions/9149e262-dd25-437e-bbd8-308555866d8a

import Mathlib
import Definitions.hex_ad.hex_f2.Def_NAGFlow_GSSpectrum_Setting

open Matrix NAGFlow.GSSpectrum

private lemma radius_of_constant {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℝ) (r : ℝ) (h : ∀ z ∈ cspec M, ‖z‖ = r) : IsSpecRadius M r := by
  obtain ⟨z, hz⟩ : (cspec M).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (M.map (algebraMap ℝ ℂ))
  refine ⟨⟨z, hz, h z hz⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (h w hw).le

private lemma singular_iff {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔ (z • (1 : Matrix n n ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff]

-- Clear the inverse in the Gauss–Seidel eigenvalue equation.
private lemma pencil {n : Type} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℝ) (hB : B.det ≠ 0) {z : ℂ} (hz : z ∈ cspec (B⁻¹ * C)) :
    (z • B.map (algebraMap ℝ ℂ) - C.map (algebraMap ℝ ℂ)).det = 0 := by
  rw [cspec, singular_iff] at hz
  have h := congrArg (fun t => (B.map (algebraMap ℝ ℂ)).det * t) hz
  rw [← det_mul, mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.map_mul,
    ← mul_assoc, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
    Matrix.one_mul, mul_zero] at h
  exact h

-- The block analogue of the two-by-two adjugate reduces singularity to one block.
private lemma block_singular {n : Type} [Fintype n] [DecidableEq n]
    (p q : ℂ) (C : Matrix n n ℂ)
    (h : (fromBlocks (p • 1) (q • 1) C (p • 1)).det = 0) :
    (p ^ 2 • (1 : Matrix n n ℂ) - q • C).det = 0 := by
  let D := p ^ 2 • (1 : Matrix n n ℂ) - q • C
  have hm : fromBlocks (p • 1) (q • 1) C (p • 1) *
      fromBlocks (p • 1) (-(q • 1)) (-C) (p • 1) = fromBlocks D 0 0 D := by
    rw [fromBlocks_multiply]
    simp [D, smul_smul, pow_two, sub_eq_add_neg, mul_comm, add_comm]
  have hd := congrArg Matrix.det hm
  rw [det_mul, h, zero_mul, det_fromBlocks_zero₁₂] at hd
  exact (mul_eq_zero.mp hd.symm).elim id id

-- A real symmetric matrix has no additional eigenvalues upon complexification.
private lemma mode_of_singular {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μ L : ℝ}
    (hA : IsQuadModel A μ L) (x y : ℂ)
    (h : (x • (1 : Matrix (Fin d) (Fin d) ℂ) - y • A.map (algebraMap ℝ ℂ)).det = 0) :
    ∃ lam ∈ spectrum ℝ A, x - y * (lam : ℂ) = 0 := by
  by_cases hy : y = 0
  · subst y
    rw [zero_smul, sub_zero, det_smul, det_one, mul_one] at h
    refine ⟨μ, hA.mu_mem, ?_⟩
    rw [zero_mul, sub_zero]
    exact of_not_not (fun hx => pow_ne_zero _ hx h)
  have hm : x / y ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [singular_iff]
    have he : x • (1 : Matrix (Fin d) (Fin d) ℂ) - y • A.map (algebraMap ℝ ℂ) =
        y • ((x / y) • (1 : Matrix (Fin d) (Fin d) ℂ) - A.map (algebraMap ℝ ℂ)) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hy]
    rw [he, det_smul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hy)
  rw [mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, charpoly_map,
    hA.symm.splits_charpoly.roots_map, Multiset.mem_map] at hm
  obtain ⟨lam, hl, he⟩ := hm
  refine ⟨lam, mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hl), ?_⟩
  change (lam : ℂ) = x / y at he
  rw [he, mul_div_cancel₀ _ hy, sub_self]

private lemma reduced_equation (lam μ α : ℝ) (hα : 0 < α) {z : ℂ}
    (hz : z ∈ cspec (ER α (RNAG lam μ))) :
    (((1 + α : ℝ) : ℂ) * z - 1) ^ 2 + ((α ^ 2 * (lam / μ - 1) : ℝ) : ℂ) * z = 0 := by
  let B := (1 : Matrix (Fin 2) (Fin 2) ℝ) - α • lowerTri2 (RNAG lam μ)
  let C := (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • (RNAG lam μ - lowerTri2 (RNAG lam μ))
  have hB : B.det ≠ 0 := by
    simp [B, det_fin_two, lowerTri2, RNAG]
    positivity
  have h := pencil B C hB hz
  simp [det_fin_two, B, C, lowerTri2, RNAG] at h
  push_cast
  linear_combination h

private lemma full_equation {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {μ L α : ℝ}
    (hA : IsQuadModel A μ L) (hα : 0 < α) {z : ℂ}
    (hz : z ∈ cspec (EG α (GNAG A μ))) :
    ∃ lam ∈ spectrum ℝ A,
      (((1 + α : ℝ) : ℂ) * z - 1) ^ 2 + ((α ^ 2 * (lam / μ - 1) : ℝ) : ℂ) * z = 0 := by
  let B := (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) - α • blockLower (GNAG A μ)
  let C := (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) +
    α • (GNAG A μ - blockLower (GNAG A μ))
  have hB : B.det ≠ 0 := by
    have e : B = fromBlocks ((1 + α) • 1) 0 ((-α) • (1 - μ⁻¹ • A)) ((1 + α) • 1) := by
      ext (i | i) (j | j) <;>
        simp [B, blockLower, GNAG, Matrix.one_apply] <;> split_ifs <;> ring
    rw [e, det_fromBlocks_zero₁₂, det_smul, det_one]
    positivity
  have h := pencil B C hB hz
  let p := ((1 + α : ℝ) : ℂ) * z - 1
  let q : ℂ := -↑α
  let r : ℂ := -z * ↑α
  let D := (1 : Matrix (Fin d) (Fin d) ℂ) - (μ : ℂ)⁻¹ • A.map (algebraMap ℝ ℂ)
  have e : z • B.map (algebraMap ℝ ℂ) - C.map (algebraMap ℝ ℂ) =
      fromBlocks (p • 1) (q • 1) (r • D) (p • 1) := by
    ext (i | i) (j | j) <;>
      simp [B, C, p, q, r, D, blockLower, GNAG, Matrix.one_apply] <;>
        split_ifs <;> push_cast <;> ring
  rw [e] at h
  have hs := block_singular p q (r • D) h
  have hd : p ^ 2 • (1 : Matrix (Fin d) (Fin d) ℂ) - q • r • D =
      (p ^ 2 - q * r) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (-(q * r * (μ : ℂ)⁻¹)) • A.map (algebraMap ℝ ℂ) := by
    simp only [D, smul_smul, smul_sub, sub_smul, neg_smul, mul_assoc]
    abel
  rw [hd] at hs
  obtain ⟨lam, hl, hv⟩ := mode_of_singular hA _ _ hs
  refine ⟨lam, hl, ?_⟩
  dsimp [p, q, r] at hv
  push_cast at hv ⊢
  simp only [div_eq_mul_inv]
  linear_combination hv

private lemma unit_norm {b : ℝ} (hb : b ^ 2 ≤ 4) {w : ℂ}
    (hw : w ^ 2 - (b : ℂ) * w + 1 = 0) : ‖w‖ = 1 := by
  have hr := congrArg Complex.re hw
  have hi := congrArg Complex.im hw
  simp [pow_two] at hr hi
  have hi' : w.im * (2 * w.re - b) = 0 := by linarith
  have he : 2 * w.re - b = 0 := by
    rcases mul_eq_zero.mp hi' with h | h
    · rw [h] at hr
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg (2 * w.re - b)]
    · exact h
  have hn : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination w.re * he - hr
  nlinarith [norm_nonneg w]

private lemma step_norm {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (ht' : t ≤ 4)
    {z : ℂ} (hz : (((1 + α : ℝ) : ℂ) * z - 1) ^ 2 + (t : ℂ) * z = 0) :
    ‖z‖ = 1 / Real.sqrt (1 + 2 * α + α ^ 2) := by
  have hs : 0 < 1 + α := by positivity
  have hb : (2 - t / (1 + α)) ^ 2 ≤ 4 := by
    have hu : t / (1 + α) ≤ 4 := (div_le_iff₀ hs).mpr (by linarith)
    have hl : 0 ≤ t / (1 + α) := by positivity
    nlinarith
  have hw : ‖((1 + α : ℝ) : ℂ) * z‖ = 1 := by
    apply unit_norm hb
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hc : ((1 + α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [sub_mul, ← mul_assoc ((t : ℂ) / _), div_mul_cancel₀ _ hc]
    linear_combination hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hw
  rw [show 1 + 2 * α + α ^ 2 = (1 + α) ^ 2 by ring, Real.sqrt_sq hs.le]
  exact (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans hw)

theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ L α : ℝ) (hA : IsQuadModel A μ L)
    (hμ : 0 < μ) (hα : 0 < α) (h127 : α ≤ 2 / Real.sqrt (kappa μ L)) :
    (∀ lam ∈ spectrum ℝ A,
        IsSpecRadius (ER α (RNAG lam μ)) (1 / Real.sqrt (1 + 2 * α + α ^ 2))) ∧
      IsSpecRadius (EG α (GNAG A μ)) (1 / Real.sqrt (1 + 2 * α + α ^ 2)) ∧
      (∀ z ∈ cspec (EG α (GNAG A μ)), ‖z‖ = 1 / Real.sqrt (1 + 2 * α + α ^ 2)) ∧
      1 / Real.sqrt (1 + 2 * α + α ^ 2) ≤ 1 / Real.sqrt (1 + 2 * α) := by
  have hL : 0 < L := lt_of_lt_of_le hμ (hA.bounds μ hA.mu_mem).2
  have hk : 0 < L / μ := div_pos hL hμ
  have hstep : α ^ 2 * (L / μ) ≤ 4 := by
    have hm := (le_div_iff₀ (Real.sqrt_pos.2 hk)).mp h127
    have hh := (sq_le_sq₀ (by positivity) (by norm_num)).mpr hm
    rw [mul_pow, Real.sq_sqrt hk.le] at hh
    norm_num at hh
    exact hh
  have bound (lam : ℝ) (hl : lam ∈ spectrum ℝ A) :
      0 ≤ α ^ 2 * (lam / μ - 1) ∧ α ^ 2 * (lam / μ - 1) ≤ 4 := by
    obtain ⟨h₁, h₂⟩ := hA.bounds lam hl
    have hlow := (one_le_div hμ).mpr h₁
    have hupp := div_le_div_of_nonneg_right h₂ hμ.le
    exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlow),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hstep⟩
  have hfull : ∀ z ∈ cspec (EG α (GNAG A μ)), ‖z‖ = 1 / Real.sqrt (1 + 2 * α + α ^ 2) := by
    intro z hz
    obtain ⟨lam, hl, he⟩ := full_equation hA hα hz
    exact step_norm hα (bound lam hl).1 (bound lam hl).2 he
  have : Nonempty (Fin d) := by
    have hm := hA.mu_mem
    rw [hA.symm.spectrum_real_eq_range_eigenvalues] at hm
    exact ⟨hm.choose⟩
  refine ⟨?_, radius_of_constant _ _ hfull, hfull, ?_⟩
  · intro lam hl
    apply radius_of_constant
    intro z hz
    exact step_norm hα (bound lam hl).1 (bound lam hl).2 (reduced_equation lam μ α hα hz)
  · exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith [sq_nonneg α]))
