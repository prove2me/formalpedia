-- Prove2me | solution 1 for IncompatRoI.example_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:35:02.67977+00:00
-- url     : https://prove2.me/submissions/419ec605-9340-4655-8327-b96b66d87c01

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

open IncompatRoI

/-- Eigenvectors with eigenvalue `1` of the six Pauli eigenprojectors. -/
noncomputable def e20wp : Fin 6 → (Fin 2 → ℂ) :=
  ![![1, 1], ![1, -1], ![1, Complex.I], ![1, -Complex.I], ![1, 0], ![0, 1]]

/-- Eigenvectors with eigenvalue `0` of the six Pauli eigenprojectors. -/
noncomputable def e20wm : Fin 6 → (Fin 2 → ℂ) :=
  ![![1, -1], ![1, 1], ![1, -Complex.I], ![1, Complex.I], ![0, 1], ![1, 0]]

private lemma proj_herm (k : Fin 6) : (pauliEigenProj k)ᴴ = pauliEigenProj k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliEigenProj, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private lemma proj_idem (k : Fin 6) : pauliEigenProj k * pauliEigenProj k = pauliEigenProj k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliEigenProj, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

private lemma proj_wp (k : Fin 6) : pauliEigenProj k *ᵥ e20wp k = e20wp k := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [pauliEigenProj, pauliX, pauliY, pauliZ, e20wp, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma proj_wm (k : Fin 6) : pauliEigenProj k *ᵥ e20wm k = 0 := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [pauliEigenProj, pauliX, pauliY, pauliZ, e20wm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma wp_ne (k : Fin 6) : e20wp k ≠ 0 := by
  fin_cases k <;> intro h <;> have := congrFun h 0 <;> have := congrFun h 1 <;> simp_all [e20wp]

private lemma wm_ne (k : Fin 6) : e20wm k ≠ 0 := by
  fin_cases k <;> intro h <;> have := congrFun h 0 <;> have := congrFun h 1 <;> simp_all [e20wm]

private lemma wp_dot (k : Fin 6) :
    0 < (star (e20wp k) ⬝ᵥ e20wp k).re ∧ (star (e20wp k) ⬝ᵥ e20wp k).im = 0 := by
  fin_cases k <;> simp [e20wp, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma proj_sum : ∑ k, pauliEigenProj k = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_six, pauliEigenProj, pauliX, pauliY, pauliZ, Matrix.sum_apply] <;> norm_num

/-- The operator norm of a Hermitian idempotent matrix is at most `1`. -/
private lemma opNorm_proj_le (P : Matrix (Fin 2) (Fin 2) ℂ) (hh : Pᴴ = P) (hi : P * P = P) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P‖ ≤ 1 := by
  set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P
  have hs : star T = T := by
    simp only [T, ← map_star, Matrix.star_eq_conjTranspose, hh]
  have hm : T * T = T := by
    simp only [T, ← map_mul, hi]
  have h := CStarRing.norm_star_mul_self (x := T)
  rw [hs, hm] at h
  nlinarith [norm_nonneg T]

/-- A lower bound for the operator norm from an eigenvector. -/
private lemma le_opNorm_of_eig (M : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) (hw : w ≠ 0) (c : ℝ)
    (hMw : M *ᵥ w = (c : ℂ) • w) : |c| ≤ opNorm M := by
  unfold opNorm
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 w)
  rw [Matrix.toEuclideanCLM_toLp, hMw, WithLp.toLp_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs] at h
  have hpos : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin 2))‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hw
    have := congrArg (WithLp.ofLp) h0
    simpa using this
  exact le_of_mul_le_mul_right h hpos

private lemma e20_mul_wp (p : ℝ) (k : Fin 6) :
    e20POVM p k *ᵥ e20wp k = (((2 - p) / 6 : ℝ) : ℂ) • e20wp k := by
  simp only [e20POVM, Matrix.add_mulVec, Matrix.smul_mulVec, proj_wp, Matrix.one_mulVec, ← add_smul]
  congr 1
  push_cast
  ring

private lemma one_sub_e20_mul_wm (p : ℝ) (k : Fin 6) :
    (1 - e20POVM p k) *ᵥ e20wm k = (((6 - p) / 6 : ℝ) : ℂ) • e20wm k := by
  simp only [e20POVM, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, proj_wm,
    Matrix.one_mulVec, smul_zero, zero_add]
  rw [show e20wm k - ((p / 6 : ℝ) : ℂ) • e20wm k = (1 - ((p / 6 : ℝ) : ℂ)) • e20wm k by
    rw [sub_smul, one_smul]]
  congr 1
  push_cast
  ring

private lemma norm_e20 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin 6) :
    opNorm (e20POVM p k) = (2 - p) / 6 := by
  apply le_antisymm
  · unfold opNorm e20POVM
    rw [map_add, map_smul, map_smul, map_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_one,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    have := opNorm_proj_le (pauliEigenProj k) (proj_herm k) (proj_idem k)
    have hc : 0 ≤ (1 - p) / 3 := by linarith
    nlinarith
  · have := le_opNorm_of_eig (e20POVM p k) (e20wp k) (wp_ne k) ((2 - p) / 6) (e20_mul_wp p k)
    rwa [abs_of_nonneg (by linarith)] at this

private lemma norm_one_sub_e20 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin 6) :
    opNorm (1 - e20POVM p k) = (6 - p) / 6 := by
  have hdec : 1 - e20POVM p k = (((1 - p) / 3 : ℝ) : ℂ) • (1 - pauliEigenProj k) +
      (((4 + p) / 6 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [e20POVM, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hh : (1 - pauliEigenProj k)ᴴ = 1 - pauliEigenProj k := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, proj_herm]
  have hi : (1 - pauliEigenProj k) * (1 - pauliEigenProj k) = 1 - pauliEigenProj k := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, proj_idem]
    abel
  apply le_antisymm
  · unfold opNorm
    rw [hdec, map_add, map_smul, map_smul, map_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_one,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    have := opNorm_proj_le (1 - pauliEigenProj k) hh hi
    have hc : 0 ≤ (1 - p) / 3 := by linarith
    nlinarith
  · have := le_opNorm_of_eig (1 - e20POVM p k) (e20wm k) (wm_ne k) ((6 - p) / 6)
      (one_sub_e20_mul_wm p k)
    rwa [abs_of_nonneg (by linarith)] at this

private lemma robMeas_e20 (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : robMeas (e20POVM p) = 1 - p := by
  unfold robMeas
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by linarith, fun k => ((1 / 3 : ℝ) : ℂ) • (1 - pauliEigenProj k), fun _ => 1 / 6,
      ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro k
      have hh : (1 - pauliEigenProj k)ᴴ = 1 - pauliEigenProj k := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, proj_herm]
      have hi : (1 - pauliEigenProj k) * (1 - pauliEigenProj k) = 1 - pauliEigenProj k := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, proj_idem]
        abel
      have hpsd : (1 - pauliEigenProj k).PosSemidef := by
        have := Matrix.posSemidef_conjTranspose_mul_self (1 - pauliEigenProj k)
        rwa [hh, hi] at this
      exact hpsd.smul (Complex.zero_le_real.mpr (by norm_num))
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_six, pauliEigenProj, pauliX, pauliY, pauliZ, Matrix.sum_apply] <;> norm_num
    · intro x; norm_num
    · simp
    · intro x
      have h2p : (1 + ((1 - p : ℝ) : ℂ)) ≠ 0 := by
        norm_cast; linarith
      rw [inv_smul_eq_iff₀ h2p]
      ext i j
      simp only [e20POVM, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast
      ring
  · rintro r ⟨hr0, N, q, hN, hq0, hqsum, heq⟩
    have key : ∀ x, (2 - p) / 6 ≤ (1 + r) * q x := by
      intro x
      have h1r : (1 + (r : ℂ)) ≠ 0 := by norm_cast; linarith
      have hE : e20POVM p x + (r : ℂ) • N x =
          (((1 + r) * q x : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have := heq x
        rw [inv_smul_eq_iff₀ h1r] at this
        rw [this, smul_smul]
        push_cast
        ring_nf
      have hv := congrArg (fun M => M *ᵥ e20wp x) hE
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, e20_mul_wp, Matrix.one_mulVec] at hv
      have hdot := congrArg (fun v => star (e20wp x) ⬝ᵥ v) hv
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
      have ht := (hN.1 x).dotProduct_mulVec_nonneg (e20wp x)
      obtain ⟨hs_re, hs_im⟩ := wp_dot x
      have hre := congrArg Complex.re hdot
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hs_im,
        mul_zero, sub_zero, zero_mul] at hre
      have htre : 0 ≤ (star (e20wp x) ⬝ᵥ (N x *ᵥ e20wp x)).re := (Complex.nonneg_iff.1 ht).1
      nlinarith
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => key x)
    rw [← Finset.mul_sum, hqsum] at hsum
    simp at hsum
    linarith

theorem solution (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∀ k, opNorm (e20POVM p k) = (2 - p) / 6 ∧ opNorm (1 - e20POVM p k) = (6 - p) / 6) ∧
      robMeas (e20POVM p) = 1 - p ∧
      2 * (Real.sqrt (robMeas (e20POVM p) + 1) - 1) ^ 2 / ((Fintype.card (Fin 2) : ℝ) - 1) =
        2 * (Real.sqrt (2 - p) - 1) ^ 2 ∧
      hmBound (e20POVM p) = (1 - p) ^ 2 / 144 := by
  have hrob := robMeas_e20 p h0 h1
  refine ⟨fun k => ⟨norm_e20 p h0 h1 k, norm_one_sub_e20 p h0 h1 k⟩, hrob, ?_, ?_⟩
  · rw [hrob, Fintype.card_fin]
    norm_num
    ring_nf
  · unfold hmBound
    have hc : ∀ x : Fin 6, (opNorm (e20POVM p x) + opNorm (1 - e20POVM p x) - 1) ^ 2 =
        ((1 - p) / 3) ^ 2 := by
      intro x
      rw [norm_e20 p h0 h1 x, norm_one_sub_e20 p h0 h1 x]
      ring
    simp only [hc, ciSup_const]
    ring
