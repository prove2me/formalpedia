-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P40.sharpLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:36:06.486095+00:00
-- url     : https://prove2.me/submissions/795ffb3d-225e-43b9-a5e4-b9083f6d342c

import Theorems.hex_34.hex_f0.Thm_QAlgorithms_Papers_Independent_Gap48_P40_binaryProfileBounds
import Theorems.hex_05.hex_7c.Thm_QAlgorithms_Papers_Independent_Gap48_P40_commutingMinimum
import Theorems.hex_82.hex_75.Thm_QAlgorithms_Papers_Independent_Gap48_P40_minimumMonotone
import Theorems.hex_ca.hex_32.Thm_QAlgorithms_Papers_Independent_Gap48_P40_distanceSpectralFloor
import Theorems.hex_85.hex_7a.Thm_QAlgorithms_Papers_Independent_Gap48_P40_commutingBinaryCompression

/-! Audenaert and Eisert, Theorem 4. The open dependency is the two-outcome
compression of a commuting pair at an interior distance. -/

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Topology Matrix.Norms.L2Operator
open Filter MeasureTheory Asymptotics
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)
open QAlgorithms.Papers.Independent.Information100.P50 (IsUINorm)
open QAlgorithms.Papers.Independent.Information100.P44 (Mat)
open QAlgorithms.Papers.Independent.Gap48.P40

-- The next three diagonal calculations are adapted from fizzyinc3's public
-- proof of P40.diagonalEquality (450ce880-d4b0-422d-92d9-5214ed360a72).
section DiagonalCalculus
open Polynomial
private lemma cfc_real_diagonal {X : Type*} [Fintype X] [DecidableEq X] (d : X → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  set A := Matrix.diagonal (fun i => (d i : ℂ)) with hA
  have hsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, hA, Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp
  set S : Finset ℝ := Finset.univ.image d
  let p : ℝ[X] := Lagrange.interpolate S id f
  have hp : ∀ i, p.eval (d i) = f (d i) := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) (r := f) (i := d i)
      (Set.injOn_id _) (Finset.mem_image_of_mem d (Finset.mem_univ i))
    exact this
  have hspec : ∀ x ∈ spectrum ℝ A, ∃ i, d i = x := by
    intro x hx
    rw [← spectrum.preimage_algebraMap ℂ, Set.mem_preimage, hA, spectrum_diagonal,
      Set.mem_range] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, by rw [Complex.coe_algebraMap] at hi; exact_mod_cast hi⟩
  have h1 : cfc f A = cfc p.eval A := by
    apply cfc_congr
    intro x hx
    obtain ⟨i, rfl⟩ := hspec x hx
    exact (hp i).symm
  rw [h1, cfc_polynomial p A]
  rw [hA, show Matrix.diagonal (fun i => (d i : ℂ)) =
    Matrix.diagonalAlgHom ℝ (fun i => (d i : ℂ)) from rfl, Polynomial.aeval_algHom_apply]
  rw [show Matrix.diagonal (fun i => (f (d i) : ℂ)) =
    Matrix.diagonalAlgHom ℝ (fun i => (f (d i) : ℂ)) from rfl]
  congr 1
  funext i
  rw [Polynomial.aeval_pi_apply₂]
  rw [show ((d i : ℝ) : ℂ) = algebraMap ℝ ℂ (d i) from rfl, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_def, Algebra.algebraMap_self, ← Polynomial.eval, hp]
  rfl
end DiagonalCalculus

private lemma relativeEntropy_supported_diagonal {X : Type*} [Fintype X] [DecidableEq X] (p q : X → ℝ)
    (hpq : ∀ i, q i = 0 → p i = 0) :
    QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
      (Matrix.diagonal (fun j => (p j : ℂ))) (Matrix.diagonal (fun j => (q j : ℂ))) =
      ((∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) : ℝ) : EReal) := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P21.relativeEntropy
  rw [if_pos]
  · rw [cfc_real_diagonal, cfc_real_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_sub,
      Matrix.trace_diagonal, Matrix.trace_diagonal, Complex.sub_re, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  · intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    funext i
    have := congrFun hv i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this ⊢
    rcases mul_eq_zero.mp this with h | h
    · rw [hpq i (by exact_mod_cast h)]; simp
    · rw [h, mul_zero]

private lemma density_diagonal {X : Type*} [Fintype X] [DecidableEq X] (m : X → ℝ)
    (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) :
    IsDensityMatrix (Matrix.diagonal (fun j => (m j : ℂ))) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun i => by simpa using h0 i), ?_⟩
  rw [Matrix.trace_diagonal]; exact_mod_cast h1


private def pairPad (n : ℕ) (a b : ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons a (Fin.cons b (fun _ => 0))

private theorem paddedBinaryStates {d : ℕ} (hd : 2 ≤ d)
    (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) (hrt : r < 1 - t) :
    ∃ rho sigma : Mat d, IsDensityMatrix rho ∧ IsDensityMatrix sigma ∧
      rho - sigma = (t : ℂ) • matrixF d ∧
      relativeEntropy rho sigma =
        relativeEntropy (Matrix.diagonal ![((r + t : ℝ) : ℂ), ((1 - r - t : ℝ) : ℂ)])
          (Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)]) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  let p := pairPad n (r + t) (1 - r - t)
  let q := pairPad n r (1 - r)
  let p₂ : Fin 2 → ℝ := ![r + t, 1 - r - t]
  let q₂ : Fin 2 → ℝ := ![r, 1 - r]
  refine ⟨Matrix.diagonal (fun i => (p i : ℂ)), Matrix.diagonal (fun i => (q i : ℂ)),
    density_diagonal p ?_ ?_, density_diagonal q ?_ ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    all_goals simp [p, pairPad] <;> linarith
  · simp [p, pairPad, Fin.sum_univ_succ]
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    all_goals simp [q, pairPad] <;> linarith
  · simp [q, pairPad, Fin.sum_univ_succ]
  · rw [Matrix.diagonal_sub, matrixF, ← Matrix.diagonal_smul]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    all_goals simp [p, q, pairPad, Pi.smul_apply, smul_eq_mul, Fin.val_succ]
  · have hp2 : Matrix.diagonal ![((r + t : ℝ) : ℂ), ((1 - r - t : ℝ) : ℂ)] =
        Matrix.diagonal (fun i => (p₂ i : ℂ)) := by
      congr 1; funext i; fin_cases i <;> rfl
    have hq2 : Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)] =
        Matrix.diagonal (fun i => (q₂ i : ℂ)) := by
      congr 1; funext i; fin_cases i <;> rfl
    have hs : ∀ i, q i = 0 → p i = 0 := by
      intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
      all_goals simp [q, p, pairPad, hr.ne', show 1 - r ≠ 0 by linarith]
    have hs₂ : ∀ i, q₂ i = 0 → p₂ i = 0 := by
      intro i
      fin_cases i <;> simp [q₂, hr.ne', show 1 - r ≠ 0 by linarith]
    rw [hp2, hq2, relativeEntropy_supported_diagonal p q hs, relativeEntropy_supported_diagonal p₂ q₂ hs₂]
    simp [p, q, p₂, q₂, pairPad, Fin.sum_univ_succ]

private theorem minimumAt_le_binaryProfile {d : ℕ} (hd : 2 ≤ d)
    (N : Mat d → ℝ) (hN : IsUINorm N) (t : ℝ) (ht : 0 ≤ t) :
    minimumAt d N (t * N (matrixF d)) ≤ binaryProfile t := by
  apply le_sInf
  rintro v ⟨r, hr, hrt, rfl⟩
  obtain ⟨rho, sigma, hρ, hσ, hΔ, hD⟩ := paddedBinaryStates hd t r ht hr hrt
  apply sInf_le
  refine ⟨rho, sigma, hρ, hσ, ?_, hD.symm⟩
  rw [hΔ, hN.2.2.2.1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

-- The right endpoint uses the diagonal evaluation adapted from the proof of P40.diagonalEquality.
private lemma profile_le_closed_binary (x r : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hr : 0 ≤ r) (hrx : r + x ≤ 1) :
    binaryProfile x ≤ relativeEntropy
      (Matrix.diagonal ![((r + x : ℝ) : ℂ), ((1 - r - x : ℝ) : ℂ)])
      (Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)]) := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · subst r
    let v : Fin 2 → ℂ := ![1, 0]
    have hfail : ¬ QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
        (Matrix.diagonal ![((0 + x : ℝ) : ℂ), ((1 - 0 - x : ℝ) : ℂ)])
        (Matrix.diagonal ![((0 : ℝ) : ℂ), ((1 - 0 : ℝ) : ℂ)]) := by
      intro hs
      have hv : v ∈ LinearMap.ker
          (Matrix.diagonal ![((0 : ℝ) : ℂ), ((1 - 0 : ℝ) : ℂ)]).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext i
        fin_cases i <;> simp [Matrix.mulVec_diagonal, v]
      have hw := hs hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      have h0 := congrFun hw (0 : Fin 2)
      simp [Matrix.mulVec_diagonal, v, hx.ne'] at h0
    rw [relativeEntropy, if_neg hfail]
    exact le_top
  · rcases lt_or_eq_of_le hrx with hinter | hlast
    · exact sInf_le ⟨r, hrpos, by linarith, rfl⟩
    · let p₂ : Fin 2 → ℝ := ![r + x, 1 - r - x]
      let q₂ : Fin 2 → ℝ := ![r, 1 - r]
      have hp : Matrix.diagonal ![((r + x : ℝ) : ℂ), ((1 - r - x : ℝ) : ℂ)] =
          Matrix.diagonal (fun i => (p₂ i : ℂ)) := by
        congr 1; funext i; fin_cases i <;> rfl
      have hs : Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)] =
          Matrix.diagonal (fun i => (q₂ i : ℂ)) := by
        congr 1; funext i; fin_cases i <;> rfl
      have hsupp : ∀ i, q₂ i = 0 → p₂ i = 0 := by
        intro i
        fin_cases i <;> simp [q₂, hrpos.ne', show 1 - r ≠ 0 by linarith]
      have hsum : (∑ i, (p₂ i * Real.log (p₂ i) - p₂ i * Real.log (q₂ i))) =
          -Real.log (1 - x) := by
        simp [Fin.sum_univ_two, p₂, q₂, hlast, show 1 - r - x = 0 by linarith]
        <;> rw [show r = 1 - x by linarith]
      rw [hp, hs, relativeEntropy_supported_diagonal p₂ q₂ hsupp, hsum]
      exact (binaryProfileBounds.1 x hx.le hx1).2.1

private theorem norm_matrixF_pos {d : ℕ} (hd : 2 ≤ d) (N : Mat d → ℝ)
    (hN : IsUINorm N) : 0 < N (matrixF d) := by
  refine lt_of_le_of_ne (hN.1 _) (fun h => ?_)
  have hF := (hN.2.1 _).mp h.symm
  have hentry := congrFun (congrFun hF ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [matrixF] at hentry

private theorem commutes_of_difference {d : ℕ} {rho sigma : Mat d}
    (h : sigma * (rho - sigma) = (rho - sigma) * sigma) :
    rho * sigma = sigma * rho := by
  rw [mul_sub, sub_mul] at h
  exact sub_left_inj.mp h.symm

private theorem profile_le_minimumAt {d : ℕ} (hd : 2 ≤ d)
    (N : Mat d → ℝ) (hN : IsUINorm N) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryProfile x ≤ minimumAt d N (x * N (matrixF d)) := by
  have hF := norm_matrixF_pos hd N hN
  have ends := (minimumMonotone hd N hN 0 0 le_rfl le_rfl hF.le).2
  rcases hx.eq_or_lt with hzero | hxpos
  · subst x
    have upper := (binaryProfileBounds.1 0 (by norm_num) (by norm_num)).2.1
    simpa [ends.1] using upper
  rcases hx1.eq_or_lt with hone | hxlt
  · subst x
    simp [ends.2]
  have hraw : 0 ≤ x * N (matrixF d) ∧ x * N (matrixF d) ≤ N (matrixF d) := by
    exact ⟨mul_nonneg hx hF.le, by simpa using mul_le_mul_of_nonneg_right hx1 hF.le⟩
  obtain ⟨rho, sigma, hρ, hσ, hdist, hcomm, hmin⟩ :=
    commutingMinimum hd N hN _ hraw
  have hnorm : rescaled N (rho - sigma) = x := by
    unfold rescaled
    rw [hdist, mul_div_cancel_right₀ _ hF.ne']
  obtain ⟨r, hr, hrx, hD⟩ :=
    commutingBinaryCompression hd N hN rho sigma hρ hσ (commutes_of_difference hcomm)
      x hnorm.symm hxpos hxlt
  exact (profile_le_closed_binary x r hxpos hxlt hr hrx).trans (hmin ▸ hD)

theorem solution {d : ℕ} (hd : 2 ≤ d) (N : Mat d → ℝ) (hN : IsUINorm N) :
    (∀ rho sigma : Mat d, IsDensityMatrix rho → IsDensityMatrix sigma →
      binaryProfile (rescaled N (rho - sigma)) ≤ relativeEntropy rho sigma) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ rho sigma : Mat d,
      IsDensityMatrix rho ∧ IsDensityMatrix sigma ∧
      rescaled N (rho - sigma) = t ∧ rho * sigma = sigma * rho ∧
      relativeEntropy rho sigma = binaryProfile t) := by
  have hF := norm_matrixF_pos hd N hN
  constructor
  · intro rho sigma hρ hσ
    let x := rescaled N (rho - sigma)
    have hx : 0 ≤ x := div_nonneg (hN.1 _) hF.le
    have hx1 : x ≤ 1 := by
      simpa [x] using distanceSpectralFloor hd N hN rho sigma hρ hσ 0 (by simpa using hσ.1)
    have hraw : x * N (matrixF d) = N (rho - sigma) := div_mul_cancel₀ _ hF.ne'
    refine (profile_le_minimumAt hd N hN x hx hx1).trans ?_
    exact sInf_le ⟨rho, sigma, hρ, hσ, hraw.symm, rfl⟩
  · intro t ht ht1
    have hraw : 0 ≤ t * N (matrixF d) ∧ t * N (matrixF d) ≤ N (matrixF d) := by
      exact ⟨mul_nonneg ht hF.le, by simpa using mul_le_mul_of_nonneg_right ht1 hF.le⟩
    obtain ⟨rho, sigma, hρ, hσ, hdist, hcomm, hmin⟩ :=
      commutingMinimum hd N hN _ hraw
    refine ⟨rho, sigma, hρ, hσ, ?_, commutes_of_difference hcomm, ?_⟩
    · unfold rescaled
      rw [hdist, mul_div_cancel_right₀ _ hF.ne']
    · exact hmin.trans (le_antisymm (minimumAt_le_binaryProfile hd N hN t ht)
        (profile_le_minimumAt hd N hN t ht ht1))

end
